# Rust programs

The crate `eml-symmetry-normalization` implements the EML models, NSGA-II, MOEA/D, experiment analysis and exact rational Bernstein bounds. The five binaries are `eml-grid`, `eml-analyze`, `eml-bernstein`, `eml-verify` and `eml-budget`.

The letter's Table 1, Figure 1 and cost ratios come from these Rust programs. The pymoo tables of Online Resource 1 come from the original Python runs in `data/original_runs.tar.gz`. Analysis of those runs with `eml-analyze` matches all 82,720 numerical cells in 27 CSV files at absolute-plus-relative tolerance `1e-12`. The archive contains the comparison record. Run times depend on the machine.

## Build and checks

```sh
cargo build --release --locked
cargo test --release --locked
cargo run --release --locked --bin eml-verify
```

The committed lockfile selects crates.io dependencies. The Rust tests contain 15 integration tests. Three compare against a large Python fixture in the data archive. Extract the archive to run those comparisons; otherwise they print a skip message. `EML_PYTHON_FIXTURE` can select another fixture path.

```sh
tar -xzf ../data/original_runs.tar.gz -C ../data
cargo test --release --locked -- --nocapture
```

`eml-verify` checks 76 numerical and exact-arithmetic results, including dimensions, worked examples, Bernstein bounds and output preservation. It writes `results/verification.json`.

## Letter Table 1 and Figure 1

The plotting script uses Matplotlib. Run it after extracting the data archive:

```sh
python3 scripts/reproduce_letter.py
```

It writes `results/table1.csv` and `../data/figures/fig_hv_flops.png` from the archived Rust analysis. Figure 1 uses median HV over 21 runs on P2 with the plain logarithm, stopping at the final original-coordinate FLOP budget for each algorithm.

To run the search and analysis again:

```sh
cargo run --release --locked --bin eml-grid -- --all --generations 350 --workers 16 --out results/budget/raw
cargo run --release --locked --bin eml-budget -- --raw-dir results/budget/raw --out results/budget/analysis --hw-flop-weights 0.758,22.86
python3 scripts/reproduce_letter.py --analysis results/budget/analysis
```

Early and final budgets are the original-run median cumulative costs at generations 10 and 200. Each run contributes its last checkpoint within the budget. The hardware estimate is `0.758*(flops-elem_calls)+22.86*elem_calls`. Each model/problem reference pools the fronts selected at the algorithm-specific final software-FLOP budgets; all four measures use that reference. Holm families contain all problems, algorithms, nonoriginal representations, indicators and budget points within one model and measure. Search-thread CPU time supplies the time budget. A new run produces new measured times.

## Online Resource 1

Regenerate the omitted Python arrays and create `results/pymoo_restored` using the commands in `../data/README.md`. Then run:

```sh
python3 scripts/audit_paper_runs.py --raw-dir results/pymoo_restored --out results/python_comparison
cargo run --release --locked --bin eml-bernstein -- --out results/bernstein
python3 scripts/paper_examples.py
```

The Python-run adapter uses NumPy. The data README describes regeneration of omitted raw arrays. `eml-bernstein --all-variants` also runs the three alternative tensor subdivision rules. `eml-bernstein --verify FILE.json` verifies a saved rational bound.

For a new 200-generation Rust grid:

```sh
cargo run --release --locked --bin eml-grid -- --all --generations 200 --workers 16 --out results/full/raw
cargo run --release --locked --bin eml-analyze -- --raw-dir results/full/raw --out results/full/analysis
```

## Hardware fit

```sh
python3 release_tools/fit_hw_flops.py ../data/original_runs/rust/perf_check_20261213_130221/perf.csv
```

The 48 measurements give weights `0.758211998` and `22.8597412`, with centered R² `0.991087277`. `scripts/perf_measure.sh` repeats the measurements on a system supporting the named performance events. The fit inputs and original event logs are archived.

The optimizer translation and its upstream license are described in `NOTICE`.
