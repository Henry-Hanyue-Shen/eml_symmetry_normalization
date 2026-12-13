# Original runs and figure

`original_runs.tar.gz` contains the numerical records and original Python programs. Extract it from the repository root:

```sh
tar -xzf data/original_runs.tar.gz -C data
sha256sum -c data/SHA256SUMS.txt
```

The checksum file uses repository-relative paths. The archive also contains a checksum list for its members. `NUMBER_MAP.md` and `NUMBER_MAP.json` map the quantities printed in the letter and Online Resource 1 to files, fields and program outputs. `REDACTIONS.md` lists publication edits to identifying metadata.

## Contents

- `experiment_v2/`: the 1,176 original pymoo runs, final fronts, population objective/constraint values, diagnostic flags, run and checkpoint metadata, 27 analysis CSVs and reference fronts. Each NPZ retains its original numerical arrays except the two omissions below.
- `bernstein_bounds/`: the six rational subdivision results used in the paper.
- `original_python/`: the experiment and Bernstein programs, tests and protocol.
- `rust/budget_full_350_hw/analysis/`: the letter's equal-budget summaries, comparisons, cost ratios, reference fronts and curves, plus the hardware fit and coverage record in its parent directory.
- `rust/full/analysis/`: the 200-generation Rust grid analysis.
- `rust/perf_check_20261213_130221/`: the 48 hardware calibration measurements, raw event logs, run records and `perf.csv` fit inputs.
- `python_fixture.json`: the large cross-language Rust test fixture.
- `checks/`: the 76-check output, worked-example arithmetic, letter Table 1, analytic constants, comparison summaries and the 82,720-cell Python analysis replay.

The letter's Table 1, Figure 1 and cost ratios use Rust. Online Resource 1's experimental tables use the original Python runs. The Rust replay matched 82,720 numerical cells and 6,528 text cells in 27 CSVs, using tolerance `1e-12 + 1e-12*abs(original)`. The largest scaled numerical difference was `1.5543122344752192e-15`. Run times depend on the machine.

## Omitted raw arrays and regeneration

The compact archive omits `checkpoint_F` (all per-generation objective fronts) and `final_X` (final decision-coordinate arrays) from the 1,176 Python NPZ files. It retains `final_F`, `population_F`, `population_G`, both numerical flag arrays, all checkpoint indices, counts and timings, and the metadata. The analysis CSVs summarize the omitted fronts. The full source data remains available to the author outside this release tree.

Regenerate those arrays using the recorded Python package versions, then combine them with the retained original timing records. From `numerics/`, after extracting the archive:

```sh
python3 -m pip install numpy==2.3.5 scipy==1.18.1 pymoo==0.6.2
python3 ../data/original_runs/original_python/experiment/run_all.py --generations 200 --workers 16 --output-dir "$PWD/results/pymoo_regenerated"
python3 scripts/restore_pymoo_arrays.py --recorded ../data/original_runs/experiment_v2/raw --regenerated results/pymoo_regenerated --out results/pymoo_restored
python3 scripts/audit_paper_runs.py --raw-dir results/pymoo_restored --out results/python_comparison
```

The restoration script compares the regenerated final fronts, population values and checkpoint indices with the retained arrays before inserting the omitted arrays. It preserves recorded run times for the comparison. Python 3.12.3 produced the original runs.

The archive also omits nine alternative tensor-bound files unused by the paper, superseded and smoke Rust runs, full Rust search populations and checkpoint fronts, build outputs, dependency copies, development notes and version-control metadata. Recreate the 350-generation search and 200-generation grid with the commands in `numerics/README.md`. The original Python protocol's earlier execution notes were replaced with the uncapped-evaluation protocol implemented by the programs.

## Figure and exact bounds

`figures/fig_hv_flops.png` is a 150-dpi black-and-white rendering of the supplied P2 plain-log hardware-FLOP curves. It uses median HV, a logarithmic FLOP axis, separate NSGA-II and MOEA/D panels, and the final original-search budget as each panel's cutoff.

From `numerics/`:

```sh
python3 scripts/reproduce_letter.py
cargo run --release --locked --bin eml-bernstein -- --all-variants --out results/bernstein
```
