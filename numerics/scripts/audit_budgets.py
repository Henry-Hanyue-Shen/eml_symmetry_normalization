#!/usr/bin/env python3
"""Independent standard-library audit of a completed budget grid and analysis.

Usage: nice -n 10 python3 scripts/audit_budgets.py results/budget_smoke_20261213_2
"""
import csv
import json
import statistics
import sys
from pathlib import Path


def audit(root):
    analysis = root / "analysis"
    metadata = json.loads((analysis / "budget_metadata.json").read_text())
    runs = [json.loads(p.read_text()) for p in sorted((root / "raw").glob("*.json"))]
    assert len(runs) == metadata["runs"]
    categories = ["model", "objectives", "decode", "variation", "selection_survival", "other"]
    for run in runs:
        gates = 3 if run["problem"] == "P1" else 7
        horizon = run["generations"]
        expected = [g for g in range(1, horizon + 1) if g <= 20 or g % 10 == 0 or g == horizon]
        assert [c["generation"] for c in run["checkpoints"]] == expected
        for checkpoint in [run] + run["checkpoints"]:
            evaluations = checkpoint.get("evaluations", checkpoint.get("n_eval"))
            assert checkpoint["eml_calls"] == evaluations * 64 * gates
            for key in ["flops", "elem_calls", "fp_compares"]:
                assert checkpoint[key] == sum(checkpoint["by_category"][c][key] for c in categories)
            if run["rep"] == "R0":
                assert checkpoint["by_category"]["decode"]["flops"] == 0
    indexed = {(r["model"], r["problem"], r["alg"], r["rep"], r["seed"]): r for r in runs}
    assert len(indexed) == len(runs)

    def rows(name):
        with (analysis / name).open() as file:
            return list(csv.DictReader(file))

    summaries = rows("budget_summary.csv")
    comparisons = rows("budget_comparisons.csv")
    costs = rows("cost_ratios.csv")
    for row in summaries:
        generation = metadata[row["budget_point"] + "_generation"]
        baseline = [indexed[(row["model"], row["problem"], row["alg"], "R0", seed)] for seed in metadata["seeds"]]
        budget = statistics.median(next(c[row["measure"]] for c in r["checkpoints"] if c["generation"] == generation) for r in baseline)
        assert float(row["budget"]) == budget
    for row in costs:
        assert float(row["eml_calls_ratio_median"]) == 1
        assert float(row["eml_calls_ratio_of_medians"]) == 1
    families = {}
    for row in comparisons:
        families.setdefault((row["model"], row["measure"]), []).append(row)
    for key, family in families.items():
        settings = {(r["problem"], r["alg"], r["rep"]) for r in runs if r["model"] == key[0] and r["rep"] != "R0"}
        assert len(family) == 4 * len(settings)
        previous = 0
        for i, row in enumerate(sorted(family, key=lambda r: float(r["p_raw"]))):
            previous = max(previous, min(1, float(row["p_raw"]) * (len(family) - i)))
            assert abs(float(row["p_holm"]) - previous) < 1e-14
    grid = json.loads(sorted(root.glob("grid_*.json"))[-1].read_text())
    verification = json.loads((root / "verification.json").read_text())
    assert verification["passed"]
    report = {
        "runs": len(runs),
        "checkpoints_checked": sum(len(r["checkpoints"]) for r in runs),
        "eml_call_identities": "pass",
        "category_totals": "pass",
        "r0_decode_zero": "pass",
        "baseline_medians": "pass",
        "eml_cost_ratios_all_one": "pass",
        "holm_family_sizes": {str(k): len(v) for k, v in families.items()},
        "holm_adjustments": "pass",
        "verify_checks": len(verification["checks"]),
        "budget_not_reached_entries": sum(int(r["budget_not_reached"]) for r in summaries),
        "cost_reach_not_reached": sum(r["reach_status"] == "not_reached" for r in costs),
        "grid_elapsed_seconds": grid["elapsed_seconds"],
        "sum_cpu_seconds": metadata["sum_cpu_seconds"],
        "estimated_full_16_worker_search_seconds": metadata["estimated_full_16_worker_seconds"],
        "estimated_full_16_worker_end_to_end_seconds": grid["elapsed_seconds"] * (1176 / len(runs)) * (250 / metadata["generations"]) * (grid["workers"] / 16),
    }
    (root / "budget_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    audit(Path(sys.argv[1]))
