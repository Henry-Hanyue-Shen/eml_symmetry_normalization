use eml_symmetry_normalization::{bernstein, cli};
use std::path::Path;
fn main() {
    cli::entry(|| {
        let a = cli::args(&["--out", "--all-variants", "--verify", "--help"])?;
        if a.contains_key("--help") {
            println!("eml-bernstein [--out DIR] [--all-variants] | --verify BOUND.json");
            return Ok(());
        }
        if let Some(p) = a.get("--verify") {
            let c = serde_json::from_reader(std::fs::File::open(p)?)?;
            println!("{}", bernstein::verify_bound(&c)?);
        } else {
            let out = a
                .get("--out")
                .map(String::as_str)
                .unwrap_or("results/bernstein");
            let r = bernstein::reproduce(Path::new(out), a.contains_key("--all-variants"))?;
            println!(
                "Equation 25 exact match: {}",
                r["paper_equation_25_exact_match"]
            );
        }
        Ok(())
    });
}
