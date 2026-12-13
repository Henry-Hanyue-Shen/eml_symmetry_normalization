# Number map

Paths beginning `original_runs/` are members of `original_runs.tar.gz`, extracted inside `data/`. `P` means `original_runs/experiment_v2`, `V` means `original_runs/checks/verification.json`, and `E` means `original_runs/checks/paper_examples.json`. `V` fields use `checks[].name` to select a check and `checks[].actual` for its result. Source-code paths beginning `numerics/` are relative to the repository root. JSON indices start at zero.

The letter's Table 1, Figure 1 and cost ratios use Rust. Online Resource 1's pymoo results use the original Python runs. `original_runs/checks/python_analysis_comparison.json` records the Rust replay of all 82,720 numerical cells and 6,528 text cells in 27 Python analysis CSVs. The comparison tolerance is `1e-12 + 1e-12*abs(original)`; its largest scaled error is `1.5543122344752192e-15`.

Mathematical constants, configuration values, tables, example arithmetic and aggregate counts are mapped below. Statement, equation, figure and citation numbers identify document locations. Bibliographic years and page references identify cited works. The source labels are indexed in NUMBER_MAP.json; TeX drawing coordinates and layout settings are excluded from printed scientific quantities.

## Letter Table 1

Select `original_runs/rust/budget_full_350_hw/analysis/budget_metadata.json: counts[]` by `measure` and `budget_point`, then sum the two logarithm rows. `numerics/scripts/reproduce_letter.py` performs this aggregation and writes `results/table1.csv`. Counts in the table below are exactly the printed entries.

| Measure | measure key | Early higher/lower/equal | Early significant HV/IGD+ | Final higher/lower | Final significant HV/IGD+ | Significant against normalization |
|---|---|---|---|---|---|---|
| FLOPs | hw_flops | 11/0/5 | 8/7 | 12/4 | 0/0 | 0 |
| EML gate evaluations | eml_calls | 11/0/5 | 6/6 | 13/3 | 0/0 | 0 |
| Run time | cpu_seconds | 11/0/5 | 5/6 | 11/5 | 0/0 | 0 |

Fields are `hv_higher`, `hv_lower`, `hv_equal`, `hv_significant_better`, `igd_plus_significant_better`, `hv_significant_worse` and `igd_plus_significant_worse`. Each row combines 16 settings, with 21 seeds each.

## Letter Figure 1 and cost statements

Every figure point is in `original_runs/rust/budget_full_350_hw/analysis/curves/poslog_P2_{nsga2,moead}_hw_flops.csv`: representation `rep`, horizontal coordinate `budget`, vertical coordinate `hv_median`. The final cutoff is `cost_ratios.csv: final_budget`, filtered to `model=poslog,problem=P2,rep=R0,measure=hw_flops` and the panel algorithm. The four representations have dimensions `6m`, `5m`, `4m+o` and `3m+2o`. The figure uses a logarithmic FLOP axis and 21-run medians.

| Printed quantity | Archive file and selection / field |
|---|---|
| NSGA-II FLOP ratio 0.83–0.93; time ratio 0.79–0.94 | `rust/budget_full_350_hw/analysis/cost_ratios.csv`, `alg=nsga2,measure=hw_flops`, full normalization (RXYZ for poslog, RXZ for stab): min/max `hw_flops_ratio_median`, `cpu_seconds_ratio_median` |
| MOEA/D FLOP ratio 0.98–1.00; time ratio 0.89–0.99 | Same selection with `alg=moead` |
| Equal gate counts, 64m per candidate | Same rows: `eml_calls_ratio_median=1`; `numerics/src/budget.rs` and `numerics/src/model.rs` |
| Final median HV lower by at most 0.018, and at most 0.001 outside P3 | `rust/budget_full_350_hw/analysis/budget_summary.csv`, `budget_point=final`, measures `hw_flops,eml_calls,cpu_seconds`: pair R0 with full normalization by model/problem/algorithm/measure and maximize R0 `hv_median` minus normalized `hv_median`; exclude P3 for the second bound |
| Early lead in 11/16, lower in 0, tied at zero in 5; final lead in 11–13 | `budget_metadata.json: counts[]`, summed as Table 1; `budget_summary.csv: hv_median` supplies the zero values |
| Generation checkpoints 1–20, then every 10 through 350 | `numerics/src/run.rs: optimize`; `budget_metadata.json: generations=350` |
| Early/final anchors 10 and 200 | `budget_metadata.json: early_generation,final_generation` |
| Hardware weights 0.758, 22.86; 48 runs; R²=0.991 | `rust/perf_check_20261213_130221/perf.csv`, response `hw_fp_ops`, predictors `sw_flops-sw_elem_calls,sw_elem_calls`; `rust/budget_full_350_hw/hardware_fit.txt`; `budget_metadata.json: hw_flop_weights` |
| 100 or 91 individuals, 20 neighbors, 21 seeds, 64 samples, two algorithms, 16 settings | `numerics/src/optim.rs`, `numerics/src/model.rs`; `budget_metadata.json: seeds`; same experimental definitions as Online Resource 1 below |
| HV reference 1.1, empty HV 0, significance p<0.05 | `numerics/src/metrics.rs: indicators`; `numerics/src/budget_analysis.rs`; `budget_comparisons.csv: p_holm` |

The abstract and introduction repeat the theorem dimensions and experimental counts mapped here. Run times depend on the machine.

## Examples 1 and 2, and the numerical transformation illustrations

Parameter slots are `(a,b,c,d,e,f)`, gate numbers in the paper start at 1, and JSON array indices start at 0. Every parameter in the paper's three-row initial table is `numerics/NUMBER_CHECKS.json: example_parameters` and `E: example1.parameters`: `(3,0,0,4,0,2)`, `(1,1,0,0,0,1)`, `(0,0,0,1,1,1)`. The graph uses `(x,x)`, `(y1,x)`, `(x,y1)`, exposes gates 2 and 3, and has `example_input=0`.

| Printed number or expression | Producing file / field or check |
|---|---|
| `y1=3+4 log 2 ≈ 5.7726` | V: `Example 1 output 1`; E: `example1.outputs[0]` |
| `y2=16 exp(3) ≈ 321.3686` | V: `Example 1 output 2`; E: `example1.outputs[1]` |
| `y3=log(4+4 log 2) ≈ 1.9129` | V: `Example 1 output 3`; E: `example1.outputs[2]` |
| Initial log arguments `2,1,4+4 log 2` | E: `example1.log_arguments` |
| `m=3`, `o=2`, `h=1`, `18` original coordinates, `13` normalized coordinates, `5` independent directions | E: `example_dimensions` (`original=6m`, `normalized=3m+2o`, `symmetry_directions=2m-o+h`) |
| Separate `X1(log 2)`: `a1=3/2`, `c1=log 2`, unchanged `y1≈5.7726` | E: `separate_transformations.X1_log2.parameters[0]` and `.outputs` |
| Separate `Y1(log 2)`: `f1=4`, `y1=3+8 log 2`, `c2=-4 log 2`, `f3=1-4 log 2`; unchanged exposed outputs | E: `separate_transformations.Y1_log2.parameters` and `.outputs` |
| Separate `Z1(2)`: `(a1,d1)=(6,8)`, `y1=6+8 log 2`, `b2=e3=1/2`; unchanged exposed outputs | E: `separate_transformations.Z1_2.parameters` and `.outputs` |
| Example 2 step 1: `t=0`, `a1=3`, `c1=0` | E: `example2.step1.parameters` |
| Step 2: `t=-log 2`, `exp(t)=1/2`, `(e1,f1)=(0,1)`, `c2=4 log 2`, `f3=1+4 log 2`, `y1=3` | E: `example2.step2.parameters` and `.outputs`; `numerics/scripts/paper_examples.py: y` computes the update |
| Step 3: `lambda=1/5`, `(a1,d1)=(3/5,4/5)`, `b2=e3=5`, `y1=3/5` | E: `example2.step3.parameters` and `.outputs`; `numerics/scripts/paper_examples.py: z` |
| Step 4: `t=-4 log 2`, `a2=16`, `c2=0` | E: `example2.step4.parameters`; `numerics/scripts/paper_examples.py: x` |
| Step 5: `t=0`, `a3=c3=0` | E: `example2.step5.parameters` |
| All 32 entries of the eight-parameter table (initial / step 2 / step 3 / step 4) | E: `example1.parameters`, `example2.step2.parameters`, `.step3.parameters`, `.step4.parameters`, at slots `a1=[0][0]`, `d1=[0][3]`, `f1=[0][5]`, `a2=[1][0]`, `b2=[1][1]`, `c2=[1][2]`, `e3=[2][4]`, `f3=[2][5]` |
| Final eight values `3/5,4/5,1,16,5,0,5,1+4 log 2` | V: `Example 2 a1`, `Example 2 d1`, `Example 2 f1`, `Example 2 a2`, `Example 2 b2`, `Example 2 c2`, `Example 2 e3`, `Example 2 f3` |
| Other `10` parameters: `b1=c1=e1=d2=e2=a3=b3=c3=0`, `f2=d3=1`; `8` changed parameters | E: `example2.step5.parameters`, `example_dimensions.unchanged_parameters`, `.changed_parameters` |
| Final unit lengths: `0²+1²=1`, `(3/5)²+(4/5)²=(9+16)/25=1`; final log arguments `1,1,4+4 log 2` | E: `example2.step5.parameters[0]` and `.log_arguments`; substitute the recorded pairs |
| Final exposed values `321.3686`, `1.9129` | E: `example2.step5.outputs[1:3]`, compared with the initial outputs by `paper_examples.py` |

The Example 2 decimals use floating arithmetic at absolute tolerance `1e-12`; the paper's rational parameter notation gives the exact mathematical values.

## Online Resource 1, Table 1

`V: dimension table` gives `[42,35,30,29,23]` for the five distinct formulas at `m=7,o=1`. The paper prints `4m+o` twice, for two different transformation families; both rows are included below.

| Table 1 row | Formula | Printed value | Producing field |
|---|---|---:|---|
| None | `6m` | 42 | V: `dimension table`, index 0; E: `table1.none` |
| X | `5m` | 35 | V: index 1; E: `table1.X` |
| Y,Z | `4m+2o` | 30 | V: index 2; E: `table1.YZ` |
| X,Z | `4m+o` | 29 | V: index 3; E: `table1.XZ` |
| X,Y | `4m+o` | 29 | V: index 3; E: `table1.XY` |
| X,Y,Z | `3m+2o` | 23 | V: index 4; E: `table1.XYZ` |

## Online Resource 1, exact examples and Table 2

The exact scalar function is `phi(y)=(y²-1)²+y/10`, with `y=aq`, `a∈[-1,1]`, `q∈[1,2]`; the output interval is `[-2,2]`, and the lift is `(y/2,2)`. The fixed gate coordinates are `b=d=e=0,f=1,c=log q`. The biobjective function is `((y-1)²,(y+1)²)`, with efficient output interval `[-1,1]` and maximum component `4` on that interval. These definitions and the analytic front are recorded in see `original_runs/original_python/bernstein/reproduce.py`, `numerics/src/bernstein.rs`, and V's `Section 7 algebra pareto_front` description. E's `section7.figure2` evaluates the plotted outputs `-3/4,0,3/4`, the lift and objective pairs, together with endpoints `-2,-1,1,2` (the figure's objective-axis values `0,4,9` follow from these).

| Printed number | Producing check / file field |
|---|---|
| `phi(-1/10)=9701/10000`, `phi(1/10)=9901/10000` | E: `section7.endpoint_losses` |
| Average `9801/10000`, midpoint loss `1` | V: `Section 7 algebra nonconvexity_average`; E: `section7.midpoint_average`, `.midpoint_loss` |
| `y_hat=-2073/2048` | V: `Bernstein 1 "1/1000000" candidate_y`; `original_runs/bernstein_bounds/bound_normalized_1e-6.json: candidate_y` |
| Lift `(-2073/4096,2)` | V: `Bernstein 1 "1/1000000" candidate_aq`; same bound: `candidate_aq` |
| Lower `-103715923169/1030792151040` | V: `Section 7 algebra paper_lower`; same bound: `lower` |
| Upper `-8850396451483/87960930222080` | V: `Section 7 algebra paper_upper`; same bound: `upper` |
| `r0=2073/2048` | V: `Section 7 algebra r` |
| `g=-5887699/10737418240` | V: `Section 7 algebra g` |
| `phi(-r0)-g²/4-lower=352014005283397/1383505805528216371200 > 0` | V: `Section 7 algebra algebraic_lower_minus_paper_lower` |
| Coefficients in the displayed sum-of-squares expansion and the expansion in `t=x-r0` | V: `Section 7 algebra coefficient_identity_verified`, `lhs_power_coefficients`, `rhs_power_coefficients`; `numerics/src/bernstein.rs: algebra` reconstructs the degree-4 polynomial |
| Factor bound `3r0²-3 > 0` | V: `Section 7 algebra minimum_factor_for_x_nonnegative` gives `309075/4194304` |
| Gap `17395363/52776558133248 < 1/10^6` | V: `Section 7 algebra paper_gap`, `gap_strictly_less_than_1e_minus_6`; normalized bound: `gap` |
| Degree `4`, tensor degree `(4,4)`, `5` and `25` coefficients per bound evaluation | E: `section7.coefficient_counts`; bound `leaves[].coefficients` has 5 entries (normalized) or a 5×5 array (tensor) |
| `1+2n` evaluations, `1+n` terminal regions after `n` splits | Bound fields `evaluations`, `terminal_regions`, with `n=len(history)`; verified by `numerics/src/bernstein.rs: verify_bound` |
| Three tolerances `10^-2,10^-4,10^-6` | `numerics/NUMBER_CHECKS.json: bernstein[].epsilon`, bound `epsilon` |

For the following table, bounds are in `original_runs/bernstein_bounds/`; Rust writes JSON-equal copies in `results/bernstein/`. The original two-dimensional procedure uses `tensor_normalized_corners-center` and normalized side lengths.

| Target / field | Original, 2D | Normalized, 1D | Files and exact check names |
|---|---:|---:|---|
| `10^-2`, evaluations | 81 | 11 | `bound_tensor_normalized_corners-center_1e-2.json` / `bound_normalized_1e-2.json`: `evaluations`; V: `Bernstein 2 "1/100" evaluations` / `Bernstein 1 "1/100" evaluations` |
| `10^-4`, evaluations | 845 | 21 | Corresponding `1e-4` files: `evaluations`; V: `Bernstein 2 "1/10000" evaluations` / `Bernstein 1 "1/10000" evaluations` |
| `10^-6`, evaluations | 8249 | 27 | Corresponding `1e-6` files: `evaluations`; V: `Bernstein 2 "1/1000000" evaluations` / `Bernstein 1 "1/1000000" evaluations` |
| `10^-6`, terminal cover | 4125 rectangles | 14 intervals | Corresponding `1e-6` files: `terminal_regions`; V: `Bernstein 2 "1/1000000" terminal_regions` / `Bernstein 1 "1/1000000" terminal_regions` |

The six saved bounds are the paper cases. Nine alternative-rule bounds are regenerated by the same programs. `eml-bernstein --all-variants` regenerates them and verifies their rational coefficients, coverage and gaps.

## Online Resource 1, experimental design and printed text

The paper's numbers come from the original Python runs in P, using pymoo 0.6.2. `R0` is original; `RX` is X only; `RXZ` is X,Z; `RXYZ` is X,Y,Z. Fully normalized means RXYZ for `poslog` and RXZ for `stab`. CSV algorithm names are `nsga2` and `moead`; the paper's B′ graph is `B2` in code.

| Printed configuration or count | File and field / computation |
|---|---|
| Three graphs: A has `m=3,o=1`; B has `m=7,o=1`, four levels; B′ has `m=7,o=2`, exposed gates 4 and 7; all listed operand pairs | `original_runs/original_python/experiment/src/graphs.py: A, B_EDGES, B, B2`; code indices are zero-based and `-1` means input x |
| Four problems, two logarithms, two algorithms: `8` instances and `16` settings | `original_runs/original_python/experiment/src/problems.py: PROBLEMS`; distinct `(model,problem)` and `(model,problem,alg)` tuples in `P/summary.csv` |
| `64` equally spaced samples in `[0.5,2.5]`; targets `sqrt(x)`, `1/(1+x²)`, `sin(2x)` | `original_runs/original_python/experiment/src/model.py: X`; `src/problems.py: TARGETS, PROBLEMS` |
| Stabilization `10^-6`, overflow objective `10^6` | `original_runs/original_python/experiment/src/model.py: evaluate_theta` (literal `1e-6`) and `BAD_OBJECTIVE` |
| Coordinate windows `[-3,3]`, angle windows `[-pi,pi]`; dimensions `6m,5m,4m+o,3m+2o`; offsets `c=0` and unit hidden pairs | `original_runs/original_python/experiment/src/representations.py: Representation`; `P/summary.csv: dimension`; same dimensions in `P/per_run.csv` |
| pymoo `0.6.2`, population `100` (P1–P3) / `91` (P4), `91` weight vectors, `20` MOEA/D neighbors | Raw NPZ `metadata.pymoo`, `.population`; `original_runs/original_python/experiment/src/run_one.py: run_one` uses Das–Dennis partitions 99 / 12; `numerics/src/optim.rs: directions, neighbors` explicitly implements the directions and 20 neighbors |
| `200` generations, `20,000` / `18,200` evaluations | `P/per_run.csv: generations,n_eval`; raw NPZ metadata has the same fields |
| `21` seeds and `21×21=441` pairs; ties count `1/2` | `P/summary.csv: n`; `P/analysis_metadata.json: seeds` is 0–20; `P/comparisons.csv: n_normalized,n_baseline`; `original_runs/original_python/experiment/src/metrics.py` computes oriented A12 |
| MOEA/D infeasibility penalty `10^6(1+max(g,0))` and positivity convention | `original_runs/original_python/experiment/src/problems.py: EMLProblem._evaluate`; `src/model.py` uses the smallest positive float for strict positivity |
| HV reference `1.1`, clipping `[0,1.1]`; empty-front HV `0`, IGD+ `infinity` | `original_runs/original_python/experiment/src/metrics.py: indicators`; `P/references/{model}_{problem}.csv: f1,f2[,f3]`; corresponding `.npz: ideal,nadir,scale,F,normalized` |
| Holm families `48` poslog / `32` stab hypotheses, two-sided tests, significance `p<0.05` | Count `P/comparisons.csv` rows by `model` including every normalized representation and both metrics; `p_raw,p_holm`; the full-normalization subset has 32 rows |
| `1176` runs, `16` worker processes, `593` seconds | `P/run_all.log`, final JSON record (final record): `submitted=completed=1176`, `workers=16`, `elapsed_seconds=593.4018872890156`; `P/analysis_metadata.json: runs=1176` |
| After `10` generations, `1000` evaluations (`910` on P4) | `P/curves/{model}_{problem}_{alg}.csv`, rows `generation=10`: `evaluations,evaluations_min,evaluations_max` |
| Early HV higher in `13/16`, lower in `0/16`, tied in `3/16`, all ties on P3 with both medians `0` | Select `generation=10` in all 16 curve CSVs and compare full-normalization `hv_median` with R0; ties are poslog/P3/nsga2, poslog/P3/moead, stab/P3/moead; `original_runs/checks/comparison.json: python.early,python.settings` |
| Final median HV higher in `14/16`, lower in `1/16`, equal in `1/16` | `P/summary.csv: hv_median`, compare full normalization to R0 by `(model,problem,alg)` at full precision; lower is stab/P4/nsga2, tie is poslog/P3/moead; `original_runs/checks/comparison.json: python.final` |
| HV `A12>0.5` in `11/16`; IGD+ in `12/16` | `P/comparisons.csv: a12_better`, full-normalization rows, separately by `metric=hv` / `igd_plus`; `original_runs/checks/comparison.json: python.a12_above_half` |
| HV A12 range `0.46–0.67` (NSGA-II), `0.49–0.87` (MOEA/D) | Min/max `P/comparisons.csv: a12_better` over full-normalization HV rows by `alg`; unrounded `[0.4557823129251701,0.6689342403628118]`, `[0.4875283446712018,0.8673469387755102]` |
| `2` Holm-significant comparisons, both favoring normalization | Full-normalization rows with `p_holm<0.05` in `P/comparisons.csv`; both `poslog,P2,moead,RXYZ` |
| Significant HV: `A12=0.87,p=0.0023`; IGD+: `A12=0.85,p=0.0057` | Same rows: `a12_better,p_holm`; HV `0.8673469387755102,0.002271932496968006`; IGD+ `0.846938775510204,0.005742655592443052` |
| poslog/MOEA/D/P2 without feasible point: `5/21` R0, `1/21` RXYZ; P4 `1/21`, `2/21` | Filter `P/per_run.csv` by those keys, count `feasible_final=0`; P3 feasibility in Table 3 is `18/21` and `20/21` |
| poslog/MOEA/D/P3: most HVs `0`; median IGD+ `6.44` versus `1.36` | `P/per_run.csv: hv` has 16/21 zeros for R0 and 13/21 for RXYZ; `P/summary.csv`, `(poslog,P3,moead,R0/RXYZ): igd_plus_median=6.43509549727197 / 1.3625611550634753` (full stored precision is authoritative) |
| X only: HV `A12>0.5` in `7/16`, versus `11/16` for full normalization | `P/comparisons.csv`, `rep=RX,metric=hv`, count `a12_better>0.5`; `original_runs/checks/comparison.json: python.rx_hv_a12_above_half` |

The early plain-log HV values quoted in the text are these cells (`generation=10`, column `hv_median`):

| Curve under `P/curves/` | R0, printed | RXYZ, printed |
|---|---:|---:|
| `poslog_P2_nsga2.csv` | 0.09 | 0.93 |
| `poslog_P2_moead.csv` | 0 | 0.97 |
| `poslog_P4_nsga2.csv` | 0.25 | 0.81 |
| `poslog_P4_moead.csv` | 0 | 0.90 |

## Online Resource 1, Table 3: every printed cell

For each row below, filter `P/summary.csv` by `(model,problem,alg)` and `rep=R0` / the listed normalized representation. HV cells are `hv_median`; IGD+ cells are `igd_plus_median`; feasible percentages are `100*feasible_run_fraction`, rounded to an integer. Effect sizes come from `P/comparisons.csv`, the same keys plus `rep=norm,baseline=R0,metric=hv` / `igd_plus`, column `a12_better` (also copied into summary columns `hv_a12_better` / `igd_plus_a12_better`). Asterisks mean the corresponding `p_holm<0.05`. Shading compares the original and normalized median columns at full precision. The table below preserves the paper's printed precision, including extra digits where necessary.

| Model | Problem | Algorithm | Norm. rep | HV orig. | HV norm. | HV A12 | IGD+ orig. | IGD+ norm. | IGD+ A12 | Feasible % orig./norm. |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| poslog | P1 | NSGA-II | RXYZ | 1.03785 | 1.03786 | 0.474 | 0.0030 | 0.0031 | 0.481 | 100/100 |
| poslog | P1 | MOEA/D | RXYZ | 1.0370 | 1.0376 | 0.748 | 0.0024 | 0.0020 | 0.719 | 100/100 |
| poslog | P2 | NSGA-II | RXYZ | 1.0372 | 1.0374 | 0.669 | 0.0033 | 0.0032 | 0.605 | 100/100 |
| poslog | P2 | MOEA/D | RXYZ | 1.0351 | 1.0370 | 0.867* | 0.0027 | 0.0021 | 0.847* | 76/95 |
| poslog | P3 | NSGA-II | RXYZ | 0.8305 | 1.0594 | 0.655 | 0.3022 | 0.0963 | 0.667 | 100/100 |
| poslog | P3 | MOEA/D | RXYZ | 0.0000 | 0.0000 | 0.574 | 6.4351 | 1.3626 | 0.628 | 86/95 |
| poslog | P4 | NSGA-II | RXYZ | 1.0803 | 1.0810 | 0.621 | 0.01055 | 0.01057 | 0.501 | 100/100 |
| poslog | P4 | MOEA/D | RXYZ | 1.0759 | 1.0797 | 0.646 | 0.0112 | 0.0103 | 0.637 | 95/90 |
| stab | P1 | NSGA-II | RXZ | 1.0377 | 1.0378 | 0.456 | 0.00303 | 0.00300 | 0.449 | 100/100 |
| stab | P1 | MOEA/D | RXZ | 1.0368 | 1.0372 | 0.655 | 0.0021 | 0.0020 | 0.644 | 100/100 |
| stab | P2 | NSGA-II | RXZ | 1.0384 | 1.0385 | 0.612 | 0.00312 | 0.00314 | 0.492 | 100/100 |
| stab | P2 | MOEA/D | RXZ | 1.0377 | 1.0380 | 0.594 | 0.0022 | 0.0020 | 0.667 | 100/100 |
| stab | P3 | NSGA-II | RXZ | 1.1997 | 1.2011 | 0.463 | 0.0064 | 0.0054 | 0.494 | 100/100 |
| stab | P3 | MOEA/D | RXZ | 1.1353 | 1.1650 | 0.512 | 0.0589 | 0.0349 | 0.512 | 100/100 |
| stab | P4 | NSGA-II | RXZ | 1.0821 | 1.0812 | 0.456 | 0.0113 | 0.0112 | 0.501 | 100/100 |
| stab | P4 | MOEA/D | RXZ | 1.0811 | 1.0815 | 0.488 | 0.0098 | 0.0094 | 0.617 | 100/100 |

## Online Resource 1, Figure 3

Every plotted datum comes from `P/curves/poslog_P2_nsga2.csv` or `P/curves/poslog_P2_moead.csv`: `rep` selects R0, RX, RXZ or RXYZ; x is `evaluations` on a logarithmic axis; y is `hv_median`. There are 20 checkpoints per representation, `generation=10,20,...,200`, with `evaluations=1000,2000,...,20000` and `n=21`: 80 points per algorithm, 160 in total. Columns `hv_q1,hv_q3` retain quartiles, but the caption specifies median curves. The full raw source is `P/raw/poslog_P2_{rep}_{alg}_s{00..20}_g200.npz`: `checkpoint_F`, `checkpoint_offsets`, `checkpoint_generations`, `checkpoint_evaluations`.


## Other mathematical constants and examples

| Printed constants or formula | Archive file and field |
|---|---|
| `6m`, `2m-o+h`, `4m+o-h`, `3m+2o`, `4m+o`, `m+h`, `5m-h`, `|S|o`; `m>=1`, `r>=1` | `original_runs/checks/paper_examples.json: example_dimensions, table1`; the general symbolic statements and hypotheses are mapped to Lean in `lean/CLAIM_MAP.md` |
| Constraint example: `a in [1,2]`, `c in [0,log 2]`, output `[1,4]`, fixed `b=d=e=0,f=1`, lifts `(y,0)` for `1<=y<=2` and `(2,log(y/2))` for `2<y<=4`, objectives `((y-1)^2,(y-4)^2)` | `original_runs/checks/analytic_constants.json: box_image` |
| Stabilized logarithm `log(log(1+exp(z))+c)`, `c>0`; two-gate parameter space dimension `12`; child `a=e=0,d=1,f=z>0`; parent `a=b=1,c=d=e=0,f=1`; derivative `z*exp(z)/((1+exp(z))*(log(1+exp(z))+c))-1<0` | `original_runs/checks/analytic_constants.json: stabilized` |
| Bernstein degree `4`, tensor degree `(4,4)`, coefficient counts `5,25`, split at `1/2`, counts `1+2n` and `1+n` | `original_runs/checks/analytic_constants.json: bernstein`; bound files `evaluations,terminal_regions,history,leaves[].coefficients` |
| Citation year `2026` | `original_runs/checks/analytic_constants.json: citation.year` |
