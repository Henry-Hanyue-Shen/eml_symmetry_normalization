use eml_symmetry_normalization::{analysis, cli};
use std::path::Path;
fn main() {
    cli::entry(|| {
        let a = cli::args(&["--raw-dir", "--out", "--output-dir", "--help"])?;
        if a.contains_key("--help") {
            println!("eml-analyze --raw-dir DIR --out DIR");
            return Ok(());
        }
        let raw = a
            .get("--raw-dir")
            .map(String::as_str)
            .unwrap_or("results/raw");
        let out = a
            .get("--out")
            .or(a.get("--output-dir"))
            .map(String::as_str)
            .unwrap_or("results/analysis");
        println!(
            "{}",
            serde_json::to_string_pretty(&analysis::analyze(Path::new(raw), Path::new(out))?)?
        );
        Ok(())
    });
}
