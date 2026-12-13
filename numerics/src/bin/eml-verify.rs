use eml_symmetry_normalization::{cli, verify};
use std::path::Path;
fn main() {
    cli::entry(|| {
        let a = cli::args(&["--checks", "--out", "--help"])?;
        if a.contains_key("--help") {
            println!("eml-verify [--checks NUMBER_CHECKS.json] [--out results/verification.json]");
            return Ok(());
        }
        let checks = a
            .get("--checks")
            .map(String::as_str)
            .unwrap_or("NUMBER_CHECKS.json");
        let out = a
            .get("--out")
            .map(String::as_str)
            .unwrap_or("results/verification.json");
        if !verify::verify(Path::new(checks), Path::new(out))? {
            return Err("one or more number checks failed".into());
        }
        Ok(())
    });
}
