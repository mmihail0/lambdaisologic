fn main() {
    #[cfg(all(target_os = "windows", target_env = "gnu"))]
    {
        if let Ok(out_dir) = std::env::var("OUT_DIR") {
            let src = std::path::Path::new("C:\\Windows\\System32\\shlwapi.dll");
            let dst = std::path::Path::new(&out_dir).join("shlwapi.dll");
            if src.exists() && !dst.exists() {
                let _ = std::fs::copy(src, &dst);
            }
            println!("cargo:rustc-link-search=native={}", out_dir);
        }
    }
}
