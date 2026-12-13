use eml_symmetry_normalization::{budget_analysis, cli};
use std::path::Path;
fn main() {
    cli::entry(|| {
        let a = cli::args(&[
            "--raw-dir",
            "--out",
            "--early-generation",
            "--final-generation",
            "--hw-flop-weights",
            "--help",
        ])?;
        if a.contains_key("--help") {
            println!("eml-budget --raw-dir DIR --out DIR [--early-generation 10] [--final-generation 200] [--hw-flop-weights 0.758,22.86]\nSmoke: --final-generation 20");
            return Ok(());
        }
        let raw = a
            .get("--raw-dir")
            .map(String::as_str)
            .unwrap_or("results/budget/raw");
        let out = a
            .get("--out")
            .map(String::as_str)
            .unwrap_or("results/budget/analysis");
        let early = a
            .get("--early-generation")
            .map(|s| s.parse())
            .transpose()?
            .unwrap_or(10);
        let final_gen = a
            .get("--final-generation")
            .map(|s| s.parse())
            .transpose()?
            .unwrap_or(200);
        let weights = a
            .get("--hw-flop-weights")
            .map(|s| s.parse())
            .transpose()?
            .unwrap_or_default();
        println!(
            "{}",
            serde_json::to_string_pretty(&budget_analysis::analyze(
                Path::new(raw),
                Path::new(out),
                early,
                final_gen,
                weights
            )?)?
        );
        Ok(())
    });
}
