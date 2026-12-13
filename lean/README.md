# Lean 4 proofs

The project uses Lean v4.15.0 and Mathlib commit `9837ca9d65d9de6fad1ef4381750ca688774e608`. The package name is `eml_symmetry_normalization`.

All three theorems of the letter are proved as stated. [`CLAIM_MAP.md`](CLAIM_MAP.md) maps 20 statements: 11 proved as stated, 4 proved under the stated differences and 5 not formalized. The stabilized normalization map and its manifold theorem, the worked numerical examples, the exact biobjective-front characterization and the Bernstein execution counts have the coverage listed there.

```sh
lake exe cache get
lake build
lake env lean Axioms.lean > axioms_output.txt
```

`lake build` builds every source library and the two audits. `Axioms.lean` prints the axiom dependencies of all 55 declarations named in the claim map. `Audit.lean` checks the transitive theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`. The project contains no proof placeholders.

The formalization represents finite DAGs with shared operands, exposed outputs and six independent coordinates per gate. Smooth embedded sets use explicit local charts. `EML/NormalizationSmooth.lean` proves smoothness, retraction, idempotence and the exact image of the normalization map. `EML/Pareto.lean` proves vector attainable-set preservation, both notions of efficiency, feasible lifts, archive indicators and scalar-bound transfer.

The project also retains the original extensions in `EMLExt/` and the top-level modules for feasible lifts and regional bounds. The claim map identifies the declarations used for the paper statements.
