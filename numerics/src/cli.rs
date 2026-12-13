use crate::run::Result;
use std::collections::BTreeMap;
pub fn args(allowed: &[&str]) -> Result<BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    let mut a = std::env::args().skip(1).peekable();
    while let Some(k) = a.next() {
        if !allowed.contains(&k.as_str()) {
            return Err(format!("unknown option {k}; available: {}", allowed.join(" ")).into());
        }
        let v = if a.peek().is_some_and(|s| !s.starts_with("--")) {
            a.next().unwrap()
        } else {
            "true".into()
        };
        if out.insert(k.clone(), v).is_some() {
            return Err(format!("duplicate option {k}").into());
        }
    }
    Ok(out)
}
pub fn entry(f: impl FnOnce() -> Result<()>) {
    if let Err(e) = f() {
        eprintln!("ERROR: {e}");
        std::process::exit(1);
    }
}
