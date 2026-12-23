# Pareto-Preserving Symmetry Normalization for EML Computation Graphs

Henry H. Shen and Xinling Liao. *Pareto-Preserving Symmetry Normalization for EML Computation Graphs*. Submitted to Genetic Programming and Evolvable Machines, 2026.

- [`lean/`](lean/) — Lean 4 proofs and claim map.
- [`numerics/`](numerics/) — Rust programs and reproduction scripts.
- [`data/`](data/) — Original runs, figure and number map.

All three theorems of the letter are formalized in Lean 4, and [`CLAIM_MAP.md`](lean/CLAIM_MAP.md) records the coverage of Online Resource 1. This repository was made with the assistance of large language models. Released under the MIT + NO CLAUDE License (MITNC-1.0) ([`LICENSE`](LICENSE)). The optimizer's upstream notice is in [`numerics/NOTICE`](numerics/NOTICE).

## Quick start

```sh
cd numerics
cargo run --release --locked --bin eml-verify
```

Regenerate Table 1 and Figure 1 from the archived Rust analysis, using Python with Matplotlib:

```sh
tar -xzf ../data/original_runs.tar.gz -C ../data
python3 scripts/reproduce_letter.py
```

![Median hypervolume against FLOPs on P2 with the plain logarithm](data/figures/fig_hv_flops.png)
Median HV over 21 runs, up to the final budget of the original search. Gray denotes symmetry normalization.

The letter's Table 1, Figure 1 and cost ratios come from these Rust programs. The pymoo tables of Online Resource 1 come from the original Python runs in `data/`, which `eml-analyze` reproduces exactly at the recorded numerical tolerance across 82,720 cells. [`data/README.md`](data/README.md) describes the retained data and regeneration of omitted raw arrays. Run times depend on the machine.
