use std::fmt;

use crate::syntax::{Span, SurfaceDecl, SurfaceExpr};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub line: usize,
    pub col: usize,
    pub message: String,
}

impl ParseError {
    pub fn new(span: Span, message: impl Into<String>) -> Self {
        Self {
            line: span.line,
            col: span.col,
            message: message.into(),
        }
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "parse error at line {}, column {}: {}",
            self.line, self.col, self.message
        )
    }
}

impl std::error::Error for ParseError {}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokenKind {
    Ident(String),
    Hole(Option<String>),
    Int(usize),
    Theorem,
    Lemma,
    Def,
    Axiom,
    Let,
    In,
    Forall,
    Fn,
    Fst,
    Snd,
    Inl,
    Inr,
    Case,
    As,
    Return,
    Of,
    Absurd,
    UnitKw,
    Not,
    TypeKw,
    Nat,
    Zero,
    Succ,
    NatElim,
    EqKw,
    Refl,
    JKw,
    Top,
    Bot,
    Either,
    Lambda,
    Dot,
    Colon,
    EqEq,
    Eq,
    Semi,
    Comma,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LAngle,
    RAngle,
    Arrow,
    FatArrow,
    Star,
    And,
    Plus,
    Or,
    Pipe,
    Tilde,
    Eof,
}

impl TokenKind {
    fn describe(&self) -> String {
        match self {
            TokenKind::Ident(s) => format!("identifier '{}'", s),
            TokenKind::Hole(None) => "'?'".to_string(),
            TokenKind::Hole(Some(s)) => format!("'?{}'", s),
            TokenKind::Int(n) => format!("integer '{}'", n),
            TokenKind::Theorem => "'theorem'".to_string(),
            TokenKind::Lemma => "'lemma'".to_string(),
            TokenKind::Def => "'def'".to_string(),
            TokenKind::Axiom => "'axiom'".to_string(),
            TokenKind::Let => "'let'".to_string(),
            TokenKind::In => "'in'".to_string(),
            TokenKind::Forall => "'forall'".to_string(),
            TokenKind::Fn => "'fn'".to_string(),
            TokenKind::Fst => "'fst'".to_string(),
            TokenKind::Snd => "'snd'".to_string(),
            TokenKind::Inl => "'inl'".to_string(),
            TokenKind::Inr => "'inr'".to_string(),
            TokenKind::Case => "'case'".to_string(),
            TokenKind::As => "'as'".to_string(),
            TokenKind::Return => "'return'".to_string(),
            TokenKind::Of => "'of'".to_string(),
            TokenKind::Absurd => "'absurd'".to_string(),
            TokenKind::UnitKw => "'unit'".to_string(),
            TokenKind::Not => "'not'".to_string(),
            TokenKind::TypeKw => "'Type'".to_string(),
            TokenKind::Nat => "'Nat'".to_string(),
            TokenKind::Zero => "'zero'".to_string(),
            TokenKind::Succ => "'succ'".to_string(),
            TokenKind::NatElim => "'natElim'".to_string(),
            TokenKind::EqKw => "'Eq'".to_string(),
            TokenKind::Refl => "'refl'".to_string(),
            TokenKind::JKw => "'J'".to_string(),
            TokenKind::Top => "'Top'".to_string(),
            TokenKind::Bot => "'Bot'".to_string(),
            TokenKind::Either => "'Either'".to_string(),
            TokenKind::Lambda => "'\\'".to_string(),
            TokenKind::Dot => "'.'".to_string(),
            TokenKind::Colon => "':'".to_string(),
            TokenKind::EqEq => "'=='".to_string(),
            TokenKind::Eq => "'='".to_string(),
            TokenKind::Semi => "';'".to_string(),
            TokenKind::Comma => "','".to_string(),
            TokenKind::LParen => "'('".to_string(),
            TokenKind::RParen => "')'".to_string(),
            TokenKind::LBracket => "'['".to_string(),
            TokenKind::RBracket => "']'".to_string(),
            TokenKind::LAngle => "'<'".to_string(),
            TokenKind::RAngle => "'>'".to_string(),
            TokenKind::Arrow => "'->'".to_string(),
            TokenKind::FatArrow => "'=>'".to_string(),
            TokenKind::Star => "'*'".to_string(),
            TokenKind::And => "'/\\'".to_string(),
            TokenKind::Plus => "'+'".to_string(),
            TokenKind::Or => "'\\/'".to_string(),
            TokenKind::Pipe => "'|'".to_string(),
            TokenKind::Tilde => "'~'".to_string(),
            TokenKind::Eof => "end of input".to_string(),
        }
    }
}

#[derive(Debug, Clone)]
struct Token {
    kind: TokenKind,
    span: Span,
    start_byte: usize,
    end_byte: usize,
}

struct Lexer {
    chars: Vec<char>,
    pos: usize,
    byte_pos: usize,
    line: usize,
    col: usize,
}

impl Lexer {
    fn new(input: &str) -> Self {
        Self {
            chars: input.chars().collect(),
            pos: 0,
            byte_pos: 0,
            line: 1,
            col: 1,
        }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn peek_next(&self) -> Option<char> {
        self.chars.get(self.pos + 1).copied()
    }

    fn span(&self) -> Span {
        Span::new(self.line, self.col)
    }

    fn advance(&mut self) -> Option<char> {
        let ch = self.chars.get(self.pos).copied()?;
        self.pos += 1;
        self.byte_pos += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
            self.col = 1;
        } else if ch != '\r' {
            self.col += 1;
        }
        Some(ch)
    }

    fn skip_line(&mut self) {
        while let Some(ch) = self.peek() {
            self.advance();
            if ch == '\n' {
                break;
            }
        }
    }

    fn skip_whitespace_and_comments(&mut self) -> Result<(), ParseError> {
        loop {
            while let Some(ch) = self.peek() {
                if ch.is_whitespace() {
                    self.advance();
                } else {
                    break;
                }
            }
            let Some(ch) = self.peek() else {
                return Ok(());
            };
            if ch == '-' && self.peek_next() == Some('-') {
                self.advance();
                self.advance();
                self.skip_line();
                continue;
            }
            if ch == '/' && self.peek_next() == Some('/') {
                self.advance();
                self.advance();
                self.skip_line();
                continue;
            }
            if ch == '/' && self.peek_next() == Some('*') {
                let start = self.span();
                self.advance();
                self.advance();
                let mut closed = false;
                while let Some(c) = self.peek() {
                    if c == '*' && self.peek_next() == Some('/') {
                        self.advance();
                        self.advance();
                        closed = true;
                        break;
                    }
                    self.advance();
                }
                if !closed {
                    return Err(ParseError::new(start, "unclosed block comment"));
                }
                continue;
            }
            return Ok(());
        }
    }

    fn read_ident(&mut self) -> String {
        let mut s = String::new();
        while let Some(ch) = self.peek() {
            if ch.is_ascii_alphanumeric() || ch == '_' || ch == '\'' {
                s.push(ch);
                self.advance();
            } else {
                break;
            }
        }
        s
    }

    fn read_number(&mut self, span: Span) -> Result<usize, ParseError> {
        let mut s = String::new();
        while let Some(ch) = self.peek() {
            if ch.is_ascii_digit() {
                s.push(ch);
                self.advance();
            } else {
                break;
            }
        }
        s.parse::<usize>()
            .map_err(|_| ParseError::new(span, format!("integer literal '{}' out of range", s)))
    }

    fn tokenize(&mut self) -> Result<Vec<Token>, ParseError> {
        let mut tokens = Vec::new();
        loop {
            self.skip_whitespace_and_comments()?;
            let span = self.span();
            let start_byte = self.byte_pos;
            let Some(ch) = self.peek() else {
                tokens.push(Token {
                    kind: TokenKind::Eof,
                    span,
                    start_byte,
                    end_byte: start_byte,
                });
                return Ok(tokens);
            };
            let kind = if ch.is_ascii_alphabetic() || ch == '_' {
                let word = self.read_ident();
                match word.as_str() {
                    "theorem" => TokenKind::Theorem,
                    "lemma" => TokenKind::Lemma,
                    "def" => TokenKind::Def,
                    "axiom" => TokenKind::Axiom,
                    "let" => TokenKind::Let,
                    "in" => TokenKind::In,
                    "forall" => TokenKind::Forall,
                    "fn" => TokenKind::Fn,
                    "fst" => TokenKind::Fst,
                    "snd" => TokenKind::Snd,
                    "inl" => TokenKind::Inl,
                    "inr" => TokenKind::Inr,
                    "case" => TokenKind::Case,
                    "as" => TokenKind::As,
                    "return" => TokenKind::Return,
                    "of" => TokenKind::Of,
                    "absurd" => TokenKind::Absurd,
                    "unit" => TokenKind::UnitKw,
                    "not" => TokenKind::Not,
                    "Type" | "Set" => TokenKind::TypeKw,
                    "Nat" => TokenKind::Nat,
                    "zero" => TokenKind::Zero,
                    "succ" => TokenKind::Succ,
                    "natElim" => TokenKind::NatElim,
                    "Eq" => TokenKind::EqKw,
                    "refl" => TokenKind::Refl,
                    "J" => TokenKind::JKw,
                    "Top" | "Unit" | "True" => TokenKind::Top,
                    "Bot" | "Void" | "False" => TokenKind::Bot,
                    "Either" => TokenKind::Either,
                    _ => TokenKind::Ident(word),
                }
            } else if ch == '?' {
                self.advance();
                let mut name = String::new();
                while let Some(c) = self.peek() {
                    if c.is_ascii_alphanumeric() || c == '_' || c == '\'' {
                        name.push(c);
                        self.advance();
                    } else {
                        break;
                    }
                }
                if name.is_empty() {
                    TokenKind::Hole(None)
                } else {
                    TokenKind::Hole(Some(name))
                }
            } else if ch.is_ascii_digit() {
                TokenKind::Int(self.read_number(span)?)
            } else {
                match ch {
                    '-' if self.peek_next() == Some('>') => {
                        self.advance();
                        self.advance();
                        TokenKind::Arrow
                    }
                    '=' if self.peek_next() == Some('>') => {
                        self.advance();
                        self.advance();
                        TokenKind::FatArrow
                    }
                    '=' if self.peek_next() == Some('=') => {
                        self.advance();
                        self.advance();
                        TokenKind::EqEq
                    }
                    '/' if self.peek_next() == Some('\\') => {
                        self.advance();
                        self.advance();
                        TokenKind::And
                    }
                    '\\' if self.peek_next() == Some('/') => {
                        self.advance();
                        self.advance();
                        TokenKind::Or
                    }
                    '→' => {
                        self.advance();
                        TokenKind::Arrow
                    }
                    '∧' | '&' => {
                        self.advance();
                        TokenKind::And
                    }
                    '∨' => {
                        self.advance();
                        TokenKind::Or
                    }
                    'λ' | '\\' => {
                        self.advance();
                        TokenKind::Lambda
                    }
                    '¬' | '~' | '!' => {
                        self.advance();
                        TokenKind::Tilde
                    }
                    '.' => {
                        self.advance();
                        TokenKind::Dot
                    }
                    ':' => {
                        self.advance();
                        TokenKind::Colon
                    }
                    '=' => {
                        self.advance();
                        TokenKind::Eq
                    }
                    ';' => {
                        self.advance();
                        TokenKind::Semi
                    }
                    ',' => {
                        self.advance();
                        TokenKind::Comma
                    }
                    '(' => {
                        self.advance();
                        TokenKind::LParen
                    }
                    ')' => {
                        self.advance();
                        TokenKind::RParen
                    }
                    '[' => {
                        self.advance();
                        TokenKind::LBracket
                    }
                    ']' => {
                        self.advance();
                        TokenKind::RBracket
                    }
                    '<' => {
                        self.advance();
                        TokenKind::LAngle
                    }
                    '>' => {
                        self.advance();
                        TokenKind::RAngle
                    }
                    '*' => {
                        self.advance();
                        TokenKind::Star
                    }
                    '+' => {
                        self.advance();
                        TokenKind::Plus
                    }
                    '|' => {
                        self.advance();
                        TokenKind::Pipe
                    }
                    other => {
                        return Err(ParseError::new(
                            span,
                            format!("unexpected character '{}'", other),
                        ));
                    }
                }
            };
            let end_byte = self.byte_pos;
            tokens.push(Token {
                kind,
                span,
                start_byte,
                end_byte,
            });
        }
    }
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0 }
    }

    fn current(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn at_eof(&self) -> bool {
        matches!(self.current().kind, TokenKind::Eof)
    }

    fn bump(&mut self) -> Token {
        let tok = self.tokens[self.pos].clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn eat(&mut self, expected: &TokenKind) -> bool {
        if &self.current().kind == expected {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: TokenKind) -> Result<Token, ParseError> {
        if self.current().kind == expected {
            Ok(self.bump())
        } else {
            let cur = self.current();
            Err(ParseError::new(
                cur.span,
                format!("expected {}, found {}", expected.describe(), cur.kind.describe()),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, Span), ParseError> {
        let cur = self.current().clone();
        match cur.kind {
            TokenKind::Ident(name) => {
                self.bump();
                Ok((name, cur.span))
            }
            other => Err(ParseError::new(
                cur.span,
                format!("expected identifier, found {}", other.describe()),
            )),
        }
    }

    fn error_here(&self, message: impl Into<String>) -> ParseError {
        let cur = self.current();
        ParseError::new(
            cur.span,
            format!("{}, found {}", message.into(), cur.kind.describe()),
        )
    }

    fn starts_lam_binder(&self) -> bool {
        matches!(self.current().kind, TokenKind::Ident(_) | TokenKind::LParen)
    }

    fn parse_lam_binders(&mut self) -> Result<Vec<(String, Option<SurfaceExpr>)>, ParseError> {
        let mut out = Vec::new();
        if self.eat(&TokenKind::LParen) {
            let mut names = Vec::new();
            let (first, _) = self.expect_ident()?;
            names.push(first);
            while matches!(self.current().kind, TokenKind::Ident(_)) {
                let (next, _) = self.expect_ident()?;
                names.push(next);
            }
            let ty = if self.eat(&TokenKind::Colon) {
                Some(self.parse_expr(true)?)
            } else {
                None
            };
            self.expect(TokenKind::RParen)?;
            for name in names {
                out.push((name, ty.clone()));
            }
        } else {
            let (first, _) = self.expect_ident()?;
            if self.eat(&TokenKind::Colon) {
                let ty = self.parse_expr(true)?;
                out.push((first, Some(ty)));
            } else {
                out.push((first, None));
            }
        }
        Ok(out)
    }

    fn parse_typed_group(&mut self) -> Option<Vec<(String, SurfaceExpr)>> {
        let saved = self.pos;
        if !self.eat(&TokenKind::LParen) {
            return None;
        }
        let mut names = Vec::new();
        while let TokenKind::Ident(name) = &self.current().kind {
            names.push(name.clone());
            self.bump();
        }
        if names.is_empty() || !self.eat(&TokenKind::Colon) {
            self.pos = saved;
            return None;
        }
        let Ok(ty) = self.parse_expr(true) else {
            self.pos = saved;
            return None;
        };
        if !self.eat(&TokenKind::RParen) {
            self.pos = saved;
            return None;
        }
        Some(names.into_iter().map(|n| (n, ty.clone())).collect())
    }

    fn try_parse_pi_telescope(&mut self) -> Option<Vec<(String, SurfaceExpr)>> {
        let saved = self.pos;
        let mut binders = Vec::new();
        while let Some(group) = self.parse_typed_group() {
            binders.extend(group);
        }
        if binders.is_empty() || !self.eat(&TokenKind::Arrow) {
            self.pos = saved;
            return None;
        }
        Some(binders)
    }

    fn try_parse_sigma_binder(&mut self) -> Option<(String, SurfaceExpr)> {
        let saved = self.pos;
        if !self.eat(&TokenKind::LParen) {
            return None;
        }
        let TokenKind::Ident(name) = self.current().kind.clone() else {
            self.pos = saved;
            return None;
        };
        self.bump();
        if !self.eat(&TokenKind::Colon) {
            self.pos = saved;
            return None;
        }
        let Ok(ty) = self.parse_expr(true) else {
            self.pos = saved;
            return None;
        };
        if !self.eat(&TokenKind::RParen) {
            self.pos = saved;
            return None;
        }
        if !self.eat(&TokenKind::Star)
            && !self.eat(&TokenKind::And)
        {
            self.pos = saved;
            return None;
        }
        Some((name, ty))
    }

    fn parse_forall_binders(&mut self) -> Result<Vec<(String, SurfaceExpr)>, ParseError> {
        let mut binders = Vec::new();
        if matches!(self.current().kind, TokenKind::LParen) {
            while matches!(self.current().kind, TokenKind::LParen) {
                self.expect(TokenKind::LParen)?;
                let mut names = Vec::new();
                let (first, _) = self.expect_ident()?;
                names.push(first);
                while matches!(self.current().kind, TokenKind::Ident(_)) {
                    let (n, _) = self.expect_ident()?;
                    names.push(n);
                }
                self.expect(TokenKind::Colon)?;
                let ty = self.parse_expr(true)?;
                self.expect(TokenKind::RParen)?;
                for n in names {
                    binders.push((n, ty.clone()));
                }
            }
        } else {
            let (name, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let ty = self.parse_expr(true)?;
            binders.push((name, ty));
        }
        Ok(binders)
    }

    fn parse_expr(&mut self, allow_eq_op: bool) -> Result<SurfaceExpr, ParseError> {
        if self.eat(&TokenKind::Lambda) || self.eat(&TokenKind::Fn) {
            if !self.starts_lam_binder() {
                return Err(self.error_here("expected parameter after lambda"));
            }
            let mut binders = Vec::new();
            while self.starts_lam_binder() {
                binders.extend(self.parse_lam_binders()?);
            }
            if !self.eat(&TokenKind::Dot) && !self.eat(&TokenKind::FatArrow) {
                return Err(self.error_here("expected '.' or '=>' after lambda parameters"));
            }
            let mut body = self.parse_expr(allow_eq_op)?;
            for (param, param_ty) in binders.into_iter().rev() {
                body = SurfaceExpr::lam(param, param_ty, body);
            }
            return Ok(body);
        }

        if self.eat(&TokenKind::Let) {
            let (name, _) = self.expect_ident()?;
            let ty = if self.eat(&TokenKind::Colon) {
                Some(Box::new(self.parse_expr(false)?))
            } else {
                None
            };
            self.expect(TokenKind::Eq)?;
            let value = self.parse_expr(true)?;
            self.expect(TokenKind::In)?;
            let body = self.parse_expr(allow_eq_op)?;
            return Ok(SurfaceExpr::Let {
                name,
                ty,
                value: Box::new(value),
                body: Box::new(body),
            });
        }

        if self.eat(&TokenKind::Forall) {
            let binders = self.parse_forall_binders()?;
            if !self.eat(&TokenKind::Comma) && !self.eat(&TokenKind::Dot) {
                return Err(self.error_here("expected ',' or '.' after forall binders"));
            }
            let mut body = self.parse_expr(allow_eq_op)?;
            for (param, domain) in binders.into_iter().rev() {
                body = SurfaceExpr::pi(param, domain, body);
            }
            return Ok(body);
        }

        if self.eat(&TokenKind::Case) {
            let scrutinee = self.parse_expr(true)?;
            let motive = if self.eat(&TokenKind::As) {
                let (z_var, _) = self.expect_ident()?;
                self.expect(TokenKind::Return)?;
                let mot = self.parse_expr(true)?;
                Some((z_var, Box::new(mot)))
            } else {
                None
            };
            self.expect(TokenKind::Of)?;
            let _ = self.eat(&TokenKind::Pipe);
            self.expect(TokenKind::Inl)?;
            let (left_var, _) = self.expect_ident()?;
            self.expect(TokenKind::FatArrow)?;
            let left_body = self.parse_expr(allow_eq_op)?;
            self.expect(TokenKind::Pipe)?;
            self.expect(TokenKind::Inr)?;
            let (right_var, _) = self.expect_ident()?;
            self.expect(TokenKind::FatArrow)?;
            let right_body = self.parse_expr(allow_eq_op)?;
            return Ok(SurfaceExpr::Case {
                scrutinee: Box::new(scrutinee),
                motive,
                left_var,
                left_body: Box::new(left_body),
                right_var,
                right_body: Box::new(right_body),
            });
        }

        self.parse_arrow(allow_eq_op)
    }

    fn parse_arrow(&mut self, allow_eq_op: bool) -> Result<SurfaceExpr, ParseError> {
        if let Some(binders) = self.try_parse_pi_telescope() {
            let mut cod = self.parse_arrow(allow_eq_op)?;
            for (param, dom) in binders.into_iter().rev() {
                cod = SurfaceExpr::pi(param, dom, cod);
            }
            return Ok(cod);
        }
        let lhs = self.parse_eq(allow_eq_op)?;
        if self.eat(&TokenKind::Arrow) {
            let rhs = self.parse_arrow(allow_eq_op)?;
            Ok(SurfaceExpr::arrow(lhs, rhs))
        } else {
            Ok(lhs)
        }
    }

    fn parse_eq(&mut self, allow_eq_op: bool) -> Result<SurfaceExpr, ParseError> {
        let lhs = self.parse_sum(allow_eq_op)?;
        if self.eat(&TokenKind::EqEq) || (allow_eq_op && self.eat(&TokenKind::Eq)) {
            let rhs = self.parse_sum(allow_eq_op)?;
            Ok(SurfaceExpr::eq_untyped(lhs, rhs))
        } else {
            Ok(lhs)
        }
    }

    fn parse_sum(&mut self, allow_eq_op: bool) -> Result<SurfaceExpr, ParseError> {
        let mut acc = self.parse_prod(allow_eq_op)?;
        while self.eat(&TokenKind::Plus) || self.eat(&TokenKind::Or) {
            let rhs = self.parse_prod(allow_eq_op)?;
            acc = SurfaceExpr::either(acc, rhs);
        }
        Ok(acc)
    }

    fn parse_prod(&mut self, allow_eq_op: bool) -> Result<SurfaceExpr, ParseError> {
        if let Some((param, domain)) = self.try_parse_sigma_binder() {
            let codomain = self.parse_prod(allow_eq_op)?;
            return Ok(SurfaceExpr::sigma(param, domain, codomain));
        }
        let mut acc = self.parse_unary()?;
        while self.eat(&TokenKind::Star) || self.eat(&TokenKind::And) {
            let rhs = self.parse_unary()?;
            acc = SurfaceExpr::prod(acc, rhs);
        }
        Ok(acc)
    }

    fn parse_unary(&mut self) -> Result<SurfaceExpr, ParseError> {
        if self.eat(&TokenKind::Tilde) || self.eat(&TokenKind::Not) {
            let inner = self.parse_unary()?;
            Ok(SurfaceExpr::not(inner))
        } else {
            self.parse_app()
        }
    }

    fn starts_atom(&self) -> bool {
        matches!(
            self.current().kind,
            TokenKind::Ident(_)
                | TokenKind::Hole(_)
                | TokenKind::Int(_)
                | TokenKind::TypeKw
                | TokenKind::Nat
                | TokenKind::Zero
                | TokenKind::Refl
                | TokenKind::Top
                | TokenKind::Bot
                | TokenKind::UnitKw
                | TokenKind::LParen
        )
    }

    fn parse_app(&mut self) -> Result<SurfaceExpr, ParseError> {
        let mut acc = self.parse_prefix()?;
        while self.starts_atom() {
            let arg = self.parse_atom()?;
            acc = SurfaceExpr::app(acc, arg);
        }
        Ok(acc)
    }

    fn parse_prefix(&mut self) -> Result<SurfaceExpr, ParseError> {
        if self.eat(&TokenKind::Fst) {
            return Ok(SurfaceExpr::fst(self.parse_atom()?));
        }
        if self.eat(&TokenKind::Snd) {
            return Ok(SurfaceExpr::snd(self.parse_atom()?));
        }
        if self.eat(&TokenKind::Inl) {
            return Ok(SurfaceExpr::inl(self.parse_atom()?));
        }
        if self.eat(&TokenKind::Inr) {
            return Ok(SurfaceExpr::inr(self.parse_atom()?));
        }
        if self.eat(&TokenKind::Succ) {
            return Ok(SurfaceExpr::succ(self.parse_atom()?));
        }
        if self.eat(&TokenKind::Absurd) {
            let ty = if self.eat(&TokenKind::LBracket) {
                let t = self.parse_expr(true)?;
                self.expect(TokenKind::RBracket)?;
                Some(t)
            } else {
                None
            };
            let proof = self.parse_atom()?;
            return Ok(SurfaceExpr::absurd(proof, ty));
        }
        if self.eat(&TokenKind::Either) {
            let (left, right) = if self.eat(&TokenKind::LAngle) {
                let l = self.parse_expr(true)?;
                self.expect(TokenKind::Comma)?;
                let r = self.parse_expr(true)?;
                self.expect(TokenKind::RAngle)?;
                (l, r)
            } else {
                let l = self.parse_atom()?;
                let r = self.parse_atom()?;
                (l, r)
            };
            return Ok(SurfaceExpr::either(left, right));
        }
        if self.eat(&TokenKind::EqKw) {
            let ty = self.parse_atom()?;
            let lhs = self.parse_atom()?;
            let rhs = self.parse_atom()?;
            return Ok(SurfaceExpr::eq_typed(ty, lhs, rhs));
        }
        if self.eat(&TokenKind::NatElim) {
            let motive = self.parse_atom()?;
            let base = self.parse_atom()?;
            let step = self.parse_atom()?;
            let target = self.parse_atom()?;
            return Ok(SurfaceExpr::NatElim {
                motive: Box::new(motive),
                base: Box::new(base),
                step: Box::new(step),
                target: Box::new(target),
            });
        }
        if self.eat(&TokenKind::JKw) {
            let ty = self.parse_atom()?;
            let motive = self.parse_atom()?;
            let refl_case = self.parse_atom()?;
            let lhs = self.parse_atom()?;
            let rhs = self.parse_atom()?;
            let eq_proof = self.parse_atom()?;
            return Ok(SurfaceExpr::J {
                ty: Box::new(ty),
                motive: Box::new(motive),
                refl_case: Box::new(refl_case),
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                eq_proof: Box::new(eq_proof),
            });
        }
        self.parse_atom()
    }

    fn parse_atom(&mut self) -> Result<SurfaceExpr, ParseError> {
        match &self.current().kind {
            TokenKind::TypeKw => {
                self.bump();
                if let TokenKind::Int(u) = self.current().kind {
                    self.bump();
                    Ok(SurfaceExpr::Universe(u))
                } else {
                    Ok(SurfaceExpr::Universe(0))
                }
            }
            TokenKind::Nat => {
                self.bump();
                Ok(SurfaceExpr::Nat)
            }
            TokenKind::Zero => {
                self.bump();
                Ok(SurfaceExpr::Zero)
            }
            TokenKind::Refl => {
                self.bump();
                Ok(SurfaceExpr::Refl)
            }
            TokenKind::Top => {
                self.bump();
                Ok(SurfaceExpr::UnitTy)
            }
            TokenKind::UnitKw => {
                self.bump();
                Ok(SurfaceExpr::Unit)
            }
            TokenKind::Bot => {
                self.bump();
                Ok(SurfaceExpr::Void)
            }
            TokenKind::Int(n) => {
                let count = *n;
                self.bump();
                let mut acc = SurfaceExpr::Zero;
                for _ in 0..count {
                    acc = SurfaceExpr::succ(acc);
                }
                Ok(acc)
            }
            TokenKind::Ident(_) => {
                let (name, _) = self.expect_ident()?;
                Ok(SurfaceExpr::Var(name))
            }
            TokenKind::Hole(name) => {
                let hole_name = name.clone();
                self.bump();
                Ok(SurfaceExpr::Hole(hole_name))
            }
            TokenKind::LParen => {
                self.bump();
                if self.eat(&TokenKind::RParen) {
                    return Ok(SurfaceExpr::Unit);
                }
                let first = self.parse_expr(true)?;
                if self.eat(&TokenKind::Colon) {
                    let ty = self.parse_expr(true)?;
                    self.expect(TokenKind::RParen)?;
                    Ok(SurfaceExpr::ann(first, ty))
                } else if self.eat(&TokenKind::Comma) {
                    let second = self.parse_expr(true)?;
                    self.expect(TokenKind::RParen)?;
                    Ok(SurfaceExpr::pair(first, second))
                } else {
                    self.expect(TokenKind::RParen)?;
                    Ok(first)
                }
            }
            _ => Err(self.error_here("expected expression")),
        }
    }

    fn parse_program_with_body_spans(&mut self) -> Result<Vec<(SurfaceDecl, Option<(usize, usize)>)>, ParseError> {
        let mut decls = Vec::new();
        while !self.at_eof() {
            let span = self.current().span;
            if self.eat(&TokenKind::Axiom) {
                let (name, _) = self.expect_ident()?;
                self.expect(TokenKind::Colon)?;
                let ty = self.parse_expr(false)?;
                let _ = self.eat(&TokenKind::Semi);
                decls.push((SurfaceDecl::Axiom { name, ty, span }, None));
            } else if self.eat(&TokenKind::Theorem)
                || self.eat(&TokenKind::Lemma)
                || self.eat(&TokenKind::Def)
            {
                let (name, _) = self.expect_ident()?;
                self.expect(TokenKind::Colon)?;
                let ty = self.parse_expr(false)?;
                self.expect(TokenKind::Eq)?;
                let body_start = self.current().start_byte;
                let body = self.parse_expr(true)?;
                let body_end = self.tokens[self.pos - 1].end_byte;
                let _ = self.eat(&TokenKind::Semi);
                decls.push((
                    SurfaceDecl::Def {
                        name,
                        ty,
                        body,
                        span,
                    },
                    Some((body_start, body_end)),
                ));
            } else {
                return Err(self.error_here("expected 'theorem', 'lemma', 'def', or 'axiom'"));
            }
        }
        Ok(decls)
    }

    fn parse_program(&mut self) -> Result<Vec<SurfaceDecl>, ParseError> {
        Ok(self
            .parse_program_with_body_spans()?
            .into_iter()
            .map(|(decl, _)| decl)
            .collect())
    }
}

pub fn parse_expr(input: &str) -> Result<SurfaceExpr, ParseError> {
    let tokens = Lexer::new(input).tokenize()?;
    let mut parser = Parser::new(tokens);
    let expr = parser.parse_expr(true)?;
    if !parser.at_eof() {
        return Err(parser.error_here("unexpected trailing token in expression"));
    }
    Ok(expr)
}

pub fn parse_goal_spec(input: &str) -> Result<(String, SurfaceExpr), ParseError> {
    let tokens = Lexer::new(input).tokenize()?;
    let mut parser = Parser::new(tokens);
    let (name, _) = parser.expect_ident()?;
    parser.expect(TokenKind::Colon)?;
    let ty = parser.parse_expr(true)?;
    if !parser.at_eof() {
        return Err(parser.error_here("unexpected trailing token in goal specification"));
    }
    Ok((name, ty))
}

pub fn parse_program(input: &str) -> Result<Vec<SurfaceDecl>, ParseError> {
    let tokens = Lexer::new(input).tokenize()?;
    let mut parser = Parser::new(tokens);
    parser.parse_program()
}

pub fn replace_decl_body_in_source(
    source: &str,
    target_name: &str,
    new_body: &str,
) -> Result<String, ParseError> {
    let tokens = Lexer::new(source).tokenize()?;
    let mut parser = Parser::new(tokens);
    let items = parser.parse_program_with_body_spans()?;
    for (decl, span_opt) in items {
        if let (SurfaceDecl::Def { name, .. }, Some((start, end))) = (decl, span_opt) {
            if name == target_name {
                return Ok(format!("{}{}{}", &source[..start], new_body, &source[end..]));
            }
        }
    }
    Err(ParseError::new(
        Span::new(1, 1),
        format!("theorem or def '{}' not found in source", target_name),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dependent_pi_sigma_and_eq() {
        let e1 = parse_expr("(A B : Type) -> (x : A) -> (y : B) -> Eq (A * B) (x, y) (x, y)").unwrap();
        assert_eq!(
            e1.to_string(),
            "(A : Type) -> (B : Type) -> (x : A) -> (y : B) -> Eq (A * B) (x, y) (x, y)"
        );
        assert_eq!(parse_expr(&e1.to_string()).unwrap(), e1);

        let e2 = parse_expr("(n : Nat) * (n == 0)").unwrap();
        assert_eq!(e2.to_string(), "(n : Nat) * (n == 0)");
        assert_eq!(parse_expr(&e2.to_string()).unwrap(), e2);

        let e3 = parse_expr("forall (n : Nat), Eq Nat (add 0 n) n").unwrap();
        assert_eq!(e3.to_string(), "(n : Nat) -> Eq Nat (add 0 n) n");
    }

    #[test]
    fn nat_literals_and_eliminators() {
        let four = parse_expr("4").unwrap();
        assert_eq!(four.to_string(), "4");
        assert_eq!(
            four,
            SurfaceExpr::succ(SurfaceExpr::succ(SurfaceExpr::succ(SurfaceExpr::succ(
                SurfaceExpr::Zero
            ))))
        );

        let add = parse_expr("\\m n. natElim (\\k. Nat) n (\\k rec. succ rec) m").unwrap();
        assert_eq!(parse_expr(&add.to_string()).unwrap(), add);
    }

    #[test]
    fn error_reporting_has_line_and_column() {
        let err = parse_expr("A -> \n  (B * )").unwrap_err();
        assert_eq!(err.line, 2);
        assert_eq!(err.col, 8);

        let err2 = parse_program("theorem t : A -> A = \\x.\n  (x").unwrap_err();
        assert_eq!(err2.line, 2);
        assert_eq!(err2.col, 5);

        let err3 = parse_expr("Eq Nat 1").unwrap_err();
        assert_eq!(err3.line, 1);
        assert_eq!(err3.col, 9);
    }
}
