use std::io;
use std::panic;
use std::path::PathBuf;
use std::time::Duration;

use crossterm::event::{self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers};
use crossterm::execute;
use crossterm::terminal::{
    disable_raw_mode, enable_raw_mode, EnterAlternateScreen, LeaveAlternateScreen,
};
use ratatui::backend::CrosstermBackend;
use ratatui::layout::{Constraint, Direction, Layout, Position};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Borders, Paragraph, Wrap};
use ratatui::{Frame, Terminal};

use curry_howard::tactics::ProofSession;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StatusMessage {
    Info(String),
    Success(String),
    Error(String),
}

pub struct TuiApp {
    pub session: ProofSession,
    pub input: String,
    pub cursor_pos: usize,
    pub status: StatusMessage,
    pub cmd_history: Vec<String>,
    pub cmd_history_idx: Option<usize>,
    pub term_scroll: u16,
    pub should_quit: bool,
}

impl TuiApp {
    pub fn new(session: ProofSession) -> Self {
        let status = if session.is_complete() {
            match session.verify_completed() {
                Ok(_) => StatusMessage::Success(
                    "[QED] Proof already complete & verified! Type 'save' or press Ctrl+S."
                        .to_string(),
                ),
                Err(e) => StatusMessage::Error(format!("verification failed: {}", e)),
            }
        } else {
            StatusMessage::Info(
                "Ready. Type a tactic (intro, exact, apply, split, left, right, destruct, induction, refl, rewrite, assumption) or 'help'."
                    .to_string(),
            )
        };
        Self {
            session,
            input: String::new(),
            cursor_pos: 0,
            status,
            cmd_history: Vec::new(),
            cmd_history_idx: None,
            term_scroll: 0,
            should_quit: false,
        }
    }

    pub fn handle_key_event(&mut self, key: KeyEvent) {
        if key.kind != KeyEventKind::Press {
            return;
        }

        if key.modifiers.contains(KeyModifiers::CONTROL) {
            match key.code {
                KeyCode::Char('c') | KeyCode::Char('q') => {
                    self.should_quit = true;
                    return;
                }
                KeyCode::Char('z') => {
                    self.do_undo();
                    return;
                }
                KeyCode::Char('y') => {
                    self.do_redo();
                    return;
                }
                KeyCode::Char('s') => {
                    self.do_save(None);
                    return;
                }
                _ => {}
            }
        }

        match key.code {
            KeyCode::Esc => {
                self.should_quit = true;
            }
            KeyCode::Tab => self.do_next_goal(),
            KeyCode::BackTab => self.do_prev_goal(),
            KeyCode::PageUp => {
                self.term_scroll = self.term_scroll.saturating_sub(3);
            }
            KeyCode::PageDown => {
                self.term_scroll = self.term_scroll.saturating_add(3);
            }
            KeyCode::Up => self.history_prev(),
            KeyCode::Down => self.history_next(),
            KeyCode::Left => {
                if self.cursor_pos > 0 {
                    let prev = prev_char_boundary(&self.input, self.cursor_pos);
                    self.cursor_pos = prev;
                }
            }
            KeyCode::Right => {
                if self.cursor_pos < self.input.len() {
                    let next = next_char_boundary(&self.input, self.cursor_pos);
                    self.cursor_pos = next;
                }
            }
            KeyCode::Home => {
                self.cursor_pos = 0;
            }
            KeyCode::End => {
                self.cursor_pos = self.input.len();
            }
            KeyCode::Backspace => {
                if self.cursor_pos > 0 {
                    let prev = prev_char_boundary(&self.input, self.cursor_pos);
                    self.input.drain(prev..self.cursor_pos);
                    self.cursor_pos = prev;
                }
            }
            KeyCode::Delete => {
                if self.cursor_pos < self.input.len() {
                    let next = next_char_boundary(&self.input, self.cursor_pos);
                    self.input.drain(self.cursor_pos..next);
                }
            }
            KeyCode::Char(c) => {
                if !key.modifiers.contains(KeyModifiers::CONTROL)
                    && !key.modifiers.contains(KeyModifiers::ALT)
                {
                    self.input.insert(self.cursor_pos, c);
                    self.cursor_pos += c.len_utf8();
                    self.cmd_history_idx = None;
                }
            }
            KeyCode::Enter => {
                self.submit_command();
            }
            _ => {}
        }
    }

    fn history_prev(&mut self) {
        if self.cmd_history.is_empty() {
            return;
        }
        let next_idx = match self.cmd_history_idx {
            None => self.cmd_history.len() - 1,
            Some(0) => 0,
            Some(i) => i - 1,
        };
        self.cmd_history_idx = Some(next_idx);
        self.input = self.cmd_history[next_idx].clone();
        self.cursor_pos = self.input.len();
    }

    fn history_next(&mut self) {
        let Some(cur) = self.cmd_history_idx else {
            return;
        };
        if cur + 1 >= self.cmd_history.len() {
            self.cmd_history_idx = None;
            self.input.clear();
            self.cursor_pos = 0;
        } else {
            let next_idx = cur + 1;
            self.cmd_history_idx = Some(next_idx);
            self.input = self.cmd_history[next_idx].clone();
            self.cursor_pos = self.input.len();
        }
    }

    fn do_undo(&mut self) {
        match self.session.undo() {
            Ok(()) => {
                self.status = StatusMessage::Info(format!(
                    "Undid last tactic ({} goal(s) open)",
                    self.session.state.goals.len()
                ));
            }
            Err(e) => self.status = StatusMessage::Error(e.to_string()),
        }
    }

    fn do_redo(&mut self) {
        match self.session.redo() {
            Ok(()) => {
                if self.session.is_complete() {
                    match self.session.verify_completed() {
                        Ok(_) => {
                            self.status = StatusMessage::Success(
                                "Redid tactic — [QED] Kernel verified!".to_string(),
                            );
                        }
                        Err(e) => self.status = StatusMessage::Error(e),
                    }
                } else {
                    self.status = StatusMessage::Info(format!(
                        "Redid tactic ({} goal(s) open)",
                        self.session.state.goals.len()
                    ));
                }
            }
            Err(e) => self.status = StatusMessage::Error(e.to_string()),
        }
    }

    fn do_next_goal(&mut self) {
        match self.session.next_goal() {
            Ok(idx) => {
                self.status = StatusMessage::Info(format!(
                    "Focused goal {}/{}",
                    idx + 1,
                    self.session.state.goals.len()
                ));
            }
            Err(e) => self.status = StatusMessage::Error(e.to_string()),
        }
    }

    fn do_prev_goal(&mut self) {
        match self.session.prev_goal() {
            Ok(idx) => {
                self.status = StatusMessage::Info(format!(
                    "Focused goal {}/{}",
                    idx + 1,
                    self.session.state.goals.len()
                ));
            }
            Err(e) => self.status = StatusMessage::Error(e.to_string()),
        }
    }

    fn do_save(&mut self, path_arg: Option<&str>) {
        let override_path = path_arg.map(PathBuf::from);
        match self.session.save_to_file(override_path.as_deref()) {
            Ok(saved_path) => {
                self.status = StatusMessage::Success(format!(
                    "Kernel-verified proof saved to '{}'",
                    saved_path.display()
                ));
            }
            Err(e) => {
                self.status = StatusMessage::Error(format!("save failed: {}", e));
            }
        }
    }

    pub fn submit_command(&mut self) {
        let raw = std::mem::take(&mut self.input);
        self.cursor_pos = 0;
        self.cmd_history_idx = None;
        let line = raw.trim();
        if line.is_empty() {
            return;
        }
        if self.cmd_history.last().map(String::as_str) != Some(line) {
            self.cmd_history.push(line.to_string());
        }

        let mut parts = line.splitn(2, char::is_whitespace);
        let cmd = parts.next().unwrap_or("");
        let rest = parts.next().unwrap_or("").trim();

        match cmd {
            "quit" | "exit" | ":q" => {
                self.should_quit = true;
            }
            "undo" | ":u" => self.do_undo(),
            "redo" | ":r" => self.do_redo(),
            "next" => self.do_next_goal(),
            "prev" => self.do_prev_goal(),
            "goal" => match rest.parse::<usize>() {
                Ok(n) => match self.session.focus_goal(n) {
                    Ok(()) => {
                        self.status = StatusMessage::Info(format!(
                            "Focused goal {}/{}",
                            n,
                            self.session.state.goals.len()
                        ));
                    }
                    Err(e) => self.status = StatusMessage::Error(e.to_string()),
                },
                Err(_) => {
                    self.status =
                        StatusMessage::Error("usage: goal <1-based-index>".to_string());
                }
            },
            "save" | ":w" => {
                let opt_path = if rest.is_empty() { None } else { Some(rest) };
                self.do_save(opt_path);
            }
            "help" | "?" => {
                self.status = StatusMessage::Info(
                    "Tactics: intro [x..], exact <t>, apply <t>, split, left, right, destruct <h> [as x y], induction <h> [as k ih], refl, rewrite [<-] <eq>, assumption | Cmds: undo, redo, next, prev, goal <n>, save [file], quit"
                        .to_string(),
                );
            }
            _ => match self.session.apply_tactic_str(line) {
                Ok(summary) => {
                    if self.session.is_complete() {
                        match self.session.verify_completed() {
                            Ok(_) => {
                                self.status = StatusMessage::Success(format!(
                                    "{} — [QED] Proof verified by kernel! Type 'save' or press Ctrl+S.",
                                    summary
                                ));
                            }
                            Err(e) => {
                                self.status = StatusMessage::Error(format!(
                                    "tactic applied, but kernel verification failed: {}",
                                    e
                                ));
                            }
                        }
                    } else {
                        self.status = StatusMessage::Info(format!(
                            "{} ({} goal(s) open)",
                            summary,
                            self.session.state.goals.len()
                        ));
                    }
                }
                Err(e) => {
                    self.status = StatusMessage::Error(e.to_string());
                }
            },
        }
    }
}

fn prev_char_boundary(s: &str, idx: usize) -> usize {
    let mut i = idx.saturating_sub(1);
    while i > 0 && !s.is_char_boundary(i) {
        i -= 1;
    }
    i
}

fn next_char_boundary(s: &str, idx: usize) -> usize {
    let mut i = idx + 1;
    while i < s.len() && !s.is_char_boundary(i) {
        i += 1;
    }
    i.min(s.len())
}

fn highlight_holes_spans(text: &str, active_hole: Option<&str>) -> Vec<Span<'static>> {
    let mut spans = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    let mut plain_start = 0usize;

    while i < bytes.len() {
        if bytes[i] == b'?' {
            if i > plain_start {
                spans.push(Span::raw(text[plain_start..i].to_string()));
            }
            let mut end = i + 1;
            while end < bytes.len()
                && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_' || bytes[end] == b'\'')
            {
                end += 1;
            }
            let token = &text[i..end];
            let hole_name = &text[i + 1..end];
            let is_active = active_hole == Some(hole_name);
            let style = if is_active {
                Style::default()
                    .fg(Color::Cyan)
                    .add_modifier(Modifier::BOLD | Modifier::UNDERLINED)
            } else {
                Style::default()
                    .fg(Color::Yellow)
                    .add_modifier(Modifier::BOLD)
            };
            spans.push(Span::styled(token.to_string(), style));
            i = end;
            plain_start = end;
        } else {
            let ch_len = text[i..].chars().next().map_or(1, char::len_utf8);
            i += ch_len;
        }
    }

    if plain_start < text.len() {
        spans.push(Span::raw(text[plain_start..].to_string()));
    }
    if spans.is_empty() {
        spans.push(Span::raw(String::new()));
    }
    spans
}

pub fn draw_ui(frame: &mut Frame, app: &TuiApp) {
    let root = Layout::default()
        .direction(Direction::Vertical)
        .constraints([
            Constraint::Min(8),
            Constraint::Length(3),
            Constraint::Length(2),
        ])
        .split(frame.area());

    let main_cols = Layout::default()
        .direction(Direction::Horizontal)
        .constraints([Constraint::Percentage(36), Constraint::Percentage(64)])
        .split(root[0]);

    let right_rows = Layout::default()
        .direction(Direction::Vertical)
        .constraints([Constraint::Percentage(55), Constraint::Percentage(45)])
        .split(main_cols[1]);

    draw_tactic_history_pane(frame, app, main_cols[0]);
    draw_goal_pane(frame, app, right_rows[0]);
    draw_proof_term_pane(frame, app, right_rows[1]);
    draw_prompt_and_status(frame, app, root[1], root[2]);
}

fn draw_tactic_history_pane(frame: &mut Frame, app: &TuiApp, area: ratatui::layout::Rect) {
    let active_branch = app.session.active_branch_steps();
    let mut lines = Vec::new();
    lines.push(Line::from(vec![
        Span::styled(
            "theorem ",
            Style::default()
                .fg(Color::Magenta)
                .add_modifier(Modifier::BOLD),
        ),
        Span::styled(
            app.session.theorem_name.clone(),
            Style::default()
                .fg(Color::White)
                .add_modifier(Modifier::BOLD),
        ),
    ]));
    lines.push(Line::from(Span::styled(
        format!("  : {}", app.session.theorem_ty_surface),
        Style::default().fg(Color::Gray),
    )));
    lines.push(Line::from(Span::styled(
        "────────────────────────",
        Style::default().fg(Color::DarkGray),
    )));

    if app.session.state.history.is_empty() {
        lines.push(Line::from(Span::styled(
            "  (no tactics applied yet)",
            Style::default().fg(Color::DarkGray),
        )));
    } else {
        for (idx, step) in app.session.state.history.iter().enumerate() {
            let indent = "  ".repeat(step.depth);
            let is_active = active_branch.contains(&idx);
            let marker = if is_active { "▸ " } else { "├─" };
            let text_style = if is_active {
                Style::default()
                    .fg(Color::Cyan)
                    .add_modifier(Modifier::BOLD)
            } else {
                Style::default().fg(Color::Gray)
            };
            lines.push(Line::from(vec![
                Span::raw(indent),
                Span::styled(marker, text_style),
                Span::styled(format!(" {}", step.tactic_text), text_style),
                Span::styled(
                    format!("  [?{}]", step.goal_name),
                    Style::default().fg(Color::DarkGray),
                ),
            ]));
        }
    }

    if !app.session.state.goals.is_empty() {
        lines.push(Line::from(""));
        let mut goal_spans = vec![Span::styled(
            "Open: ",
            Style::default().fg(Color::DarkGray),
        )];
        for (i, g) in app.session.state.goals.iter().enumerate() {
            let is_cur = i == app.session.state.active_goal_idx;
            let st = if is_cur {
                Style::default()
                    .fg(Color::Black)
                    .bg(Color::Cyan)
                    .add_modifier(Modifier::BOLD)
            } else {
                Style::default().fg(Color::Yellow)
            };
            goal_spans.push(Span::styled(format!(" {}: ?{} ", i + 1, g.name), st));
            goal_spans.push(Span::raw(" "));
        }
        lines.push(Line::from(goal_spans));
    }

    let pane = Paragraph::new(lines)
        .block(
            Block::default()
                .borders(Borders::ALL)
                .title(" tactic script & history "),
        )
        .wrap(Wrap { trim: false });
    frame.render_widget(pane, area);
}

fn draw_goal_pane(frame: &mut Frame, app: &TuiApp, area: ratatui::layout::Rect) {
    let total = app.session.state.goals.len();
    let title = if let Some(g) = app.session.active_goal() {
        format!(
            " hypotheses & goal [{}/{}: ?{}] ",
            app.session.state.active_goal_idx + 1,
            total,
            g.name
        )
    } else {
        " hypotheses & goal [0 remaining — qed] ".to_string()
    };

    let mut lines = Vec::new();
    if let Some(goal) = app.session.active_goal() {
        if goal.hypotheses.is_empty() {
            lines.push(Line::from(Span::styled(
                "  (no local hypotheses)",
                Style::default().fg(Color::DarkGray),
            )));
        } else {
            for hyp in &goal.hypotheses {
                let tag = if hyp.is_let { " (let)" } else { "" };
                lines.push(Line::from(vec![
                    Span::styled(
                        format!("  {}", hyp.name),
                        Style::default()
                            .fg(Color::Yellow)
                            .add_modifier(Modifier::BOLD),
                    ),
                    Span::raw(format!(" : {}{}", hyp.ty_surface, tag)),
                ]));
            }
        }
        lines.push(Line::from(Span::styled(
            "────────────────────────────────────────",
            Style::default().fg(Color::DarkGray),
        )));
        lines.push(Line::from(vec![
            Span::styled(
                "  ⊢ ",
                Style::default()
                    .fg(Color::Green)
                    .add_modifier(Modifier::BOLD),
            ),
            Span::styled(
                goal.target_surface.to_string(),
                Style::default()
                    .fg(Color::White)
                    .add_modifier(Modifier::BOLD),
            ),
        ]));
    } else {
        let banner_style = Style::default()
            .fg(Color::Green)
            .add_modifier(Modifier::BOLD);
        lines.push(Line::from(""));
        lines.push(Line::from(Span::styled(
            "  [QED] Zero open goals remaining!",
            banner_style,
        )));
        match app.session.verify_completed() {
            Ok(_) => {
                lines.push(Line::from(Span::styled(
                    "  Verified by strict λΠ NbE type checker.",
                    Style::default().fg(Color::Green),
                )));
                lines.push(Line::from(Span::styled(
                    "  Press Ctrl+S or enter 'save [path]' to export pure v0.3 proof.",
                    Style::default().fg(Color::Gray),
                )));
            }
            Err(e) => {
                lines.push(Line::from(Span::styled(
                    format!("  Kernel check error: {}", e),
                    Style::default().fg(Color::Red),
                )));
            }
        }
    }

    let pane = Paragraph::new(lines)
        .block(Block::default().borders(Borders::ALL).title(title))
        .wrap(Wrap { trim: false });
    frame.render_widget(pane, area);
}

fn draw_proof_term_pane(frame: &mut Frame, app: &TuiApp, area: ratatui::layout::Rect) {
    let live_str = app.session.live_proof_surface().to_string();
    let active_hole = app.session.active_goal().map(|g| g.name.as_str());
    let spans = highlight_holes_spans(&live_str, active_hole);
    let pane = Paragraph::new(Line::from(spans))
        .block(
            Block::default()
                .borders(Borders::ALL)
                .title(" live synthesized proof term "),
        )
        .wrap(Wrap { trim: false })
        .scroll((app.term_scroll, 0));
    frame.render_widget(pane, area);
}

fn draw_prompt_and_status(
    frame: &mut Frame,
    app: &TuiApp,
    prompt_area: ratatui::layout::Rect,
    status_area: ratatui::layout::Rect,
) {
    let prefix = "tactic> ";
    let prompt_line = Line::from(vec![
        Span::styled(
            prefix,
            Style::default()
                .fg(Color::Cyan)
                .add_modifier(Modifier::BOLD),
        ),
        Span::raw(app.input.as_str()),
    ]);
    let prompt = Paragraph::new(prompt_line).block(
        Block::default()
            .borders(Borders::ALL)
            .title(" command prompt "),
    );
    frame.render_widget(prompt, prompt_area);

    let typed_before_cursor = &app.input[..app.cursor_pos.min(app.input.len())];
    let col_offset = (prefix.chars().count() + typed_before_cursor.chars().count()) as u16;
    let max_x = prompt_area.x + prompt_area.width.saturating_sub(2);
    let cursor_x = (prompt_area.x + 1 + col_offset).min(max_x);
    let cursor_y = prompt_area.y + 1;
    frame.set_cursor_position(Position::new(cursor_x, cursor_y));

    let (status_text, status_style) = match &app.status {
        StatusMessage::Info(msg) => (msg.as_str(), Style::default().fg(Color::Cyan)),
        StatusMessage::Success(msg) => (
            msg.as_str(),
            Style::default()
                .fg(Color::Green)
                .add_modifier(Modifier::BOLD),
        ),
        StatusMessage::Error(msg) => (
            msg.as_str(),
            Style::default().fg(Color::Red).add_modifier(Modifier::BOLD),
        ),
    };
    let status_lines = vec![
        Line::from(Span::styled(status_text, status_style)),
        Line::from(Span::styled(
            "Keys: Enter=run | Tab/S-Tab=next/prev goal | Ctrl+Z/Y=undo/redo | Ctrl+S=save | PgUp/PgDn=scroll | Esc=quit",
            Style::default().fg(Color::DarkGray),
        )),
    ];
    let status_widget = Paragraph::new(status_lines);
    frame.render_widget(status_widget, status_area);
}

struct TerminalGuard;

impl TerminalGuard {
    fn enter() -> io::Result<Self> {
        enable_raw_mode()?;
        if let Err(e) = execute!(io::stdout(), EnterAlternateScreen) {
            let _ = disable_raw_mode();
            return Err(e);
        }
        Ok(Self)
    }
}

impl Drop for TerminalGuard {
    fn drop(&mut self) {
        let _ = disable_raw_mode();
        let _ = execute!(io::stdout(), LeaveAlternateScreen);
    }
}

pub fn run_tui(session: ProofSession) -> io::Result<()> {
    let prev_hook = panic::take_hook();
    panic::set_hook(Box::new(move |info| {
        let _ = disable_raw_mode();
        let _ = execute!(io::stdout(), LeaveAlternateScreen);
        prev_hook(info);
    }));

    let _guard = TerminalGuard::enter()?;
    let backend = CrosstermBackend::new(io::stdout());
    let mut terminal = Terminal::new(backend)?;
    terminal.clear()?;

    let mut app = TuiApp::new(session);

    loop {
        terminal.draw(|f| draw_ui(f, &app))?;
        if app.should_quit {
            break;
        }
        if event::poll(Duration::from_millis(100))? {
            if let Event::Key(key) = event::read()? {
                app.handle_key_event(key);
                if app.should_quit {
                    break;
                }
            }
        }
    }

    terminal.show_cursor()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use curry_howard::parser::parse_expr;
    use curry_howard::typecheck::Context;
    use ratatui::backend::TestBackend;

    #[test]
    fn tui_app_renders_panes_ignores_release_events_and_reaches_qed() {
        let goal = parse_expr("(A : Type) -> A -> A").unwrap();
        let session =
            ProofSession::new(Context::new(), "id".to_string(), &goal, None, None).unwrap();
        let mut app = TuiApp::new(session);

        let release_char = KeyEvent {
            code: KeyCode::Char('x'),
            modifiers: KeyModifiers::NONE,
            kind: KeyEventKind::Release,
            state: crossterm::event::KeyEventState::NONE,
        };
        app.handle_key_event(release_char);
        assert!(app.input.is_empty());

        for ch in "intros A x".chars() {
            app.handle_key_event(KeyEvent::new(KeyCode::Char(ch), KeyModifiers::NONE));
        }
        app.handle_key_event(KeyEvent::new(KeyCode::Enter, KeyModifiers::NONE));
        assert_eq!(app.session.state.goals.len(), 1);
        assert_eq!(app.session.state.history.len(), 1);

        let backend = TestBackend::new(100, 30);
        let mut terminal = Terminal::new(backend).unwrap();
        terminal.draw(|f| draw_ui(f, &app)).unwrap();
        let buf = terminal.backend().buffer();
        let rendered: String = buf.content().iter().map(|c| c.symbol()).collect();
        assert!(rendered.contains("tactic script & history"));
        assert!(rendered.contains("hypotheses & goal"));
        assert!(rendered.contains("live synthesized proof term"));
        assert!(rendered.contains("intros A x"));

        for ch in "assumption".chars() {
            app.handle_key_event(KeyEvent::new(KeyCode::Char(ch), KeyModifiers::NONE));
        }
        app.handle_key_event(KeyEvent::new(KeyCode::Enter, KeyModifiers::NONE));
        assert!(app.session.is_complete());
        assert!(matches!(app.status, StatusMessage::Success(_)));

        terminal.draw(|f| draw_ui(f, &app)).unwrap();
        let rendered_done: String = terminal
            .backend()
            .buffer()
            .content()
            .iter()
            .map(|c| c.symbol())
            .collect();
        assert!(rendered_done.contains("[QED]"));
    }
}
