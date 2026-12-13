#!/usr/bin/env python3
"""Fit hardware FP ops = A * (sw_flops - sw_elem_calls) + B * sw_elem_calls.

Uses ordinary least squares without an intercept and only the Python standard
library. Input is the perf.csv schema produced by ../release_tools/perf_measure.sh.
"""

import argparse
import csv
import math
import statistics
from collections import defaultdict


def read_rows(path):
    with open(path, newline="") as stream:
        reader = csv.DictReader(stream)
        required = {"model", "problem", "alg", "rep", "seed", "hw_fp_ops",
                    "sw_flops", "sw_elem_calls"}
        missing = required - set(reader.fieldnames or [])
        if missing:
            raise ValueError(f"missing CSV columns: {', '.join(sorted(missing))}")
        rows = list(reader)
    seen = set()
    for line, row in enumerate(rows, 2):
        for key in required:
            if row[key] is None or not row[key].strip():
                raise ValueError(f"line {line}: missing {key}")
        for key in ("hw_fp_ops", "sw_flops", "sw_elem_calls"):
            row[key] = float(row[key])
            if not math.isfinite(row[key]) or row[key] < 0:
                raise ValueError(f"line {line}: invalid {key}")
        if row["hw_fp_ops"] == 0 or row["sw_flops"] < row["sw_elem_calls"]:
            raise ValueError(f"line {line}: need hw_fp_ops > 0 and sw_flops >= sw_elem_calls")
        identity = tuple(row[k] for k in ("model", "problem", "alg", "rep", "seed"))
        if identity in seen:
            raise ValueError(f"line {line}: duplicate run {identity}")
        seen.add(identity)
    return rows


def fit(rows):
    if len(rows) < 2:
        raise ValueError("need at least two runs")
    x = [r["sw_flops"] - r["sw_elem_calls"] for r in rows]
    z = [r["sw_elem_calls"] for r in rows]
    y = [r["hw_fp_ops"] for r in rows]
    # Scale both columns before the two-column normal equations.
    sx, sz = max(x), max(z)
    if sx <= 0 or sz <= 0:
        raise ValueError("cannot identify both weights: zero predictor column")
    x, z = [v / sx for v in x], [v / sz for v in z]
    dot = lambda a, b: math.fsum(u * v for u, v in zip(a, b))
    xx, xz, zz = dot(x, x), dot(x, z), dot(z, z)
    xy, zy = dot(x, y), dot(z, y)
    det = xx * zz - xz * xz
    if det <= 1e-12 * xx * zz:
        raise ValueError("cannot identify both weights: collinear predictor columns")
    a = (xy * zz - zy * xz) / det / sx
    b = (zy * xx - xy * xz) / det / sz
    predicted = [a * u * sx + b * v * sz for u, v in zip(x, z)]
    residuals = [p - actual for p, actual in zip(predicted, y)]
    sse = dot(residuals, residuals)
    mean = statistics.mean(y)
    sst = math.fsum((v - mean) ** 2 for v in y)
    relative = [abs(e) / actual for e, actual in zip(residuals, y)]
    return dict(a=a, b=b, n=len(rows), r2=1 - sse / sst if sst else math.nan,
                rmse=math.sqrt(sse / len(rows)),
                median_relative_error=statistics.median(relative),
                max_relative_error=max(relative))


def hardware_ratios(rows):
    groups = defaultdict(lambda: defaultdict(dict))
    for row in rows:
        key = tuple(row[k] for k in ("model", "problem", "alg"))
        groups[key][row["rep"]][row["seed"]] = row["hw_fp_ops"]
    result = []
    for setting, reps in sorted(groups.items()):
        for rep, normalized in sorted(reps.items()):
            if rep == "R0":
                continue
            baseline = reps.get("R0", {})
            if baseline.keys() != normalized.keys():
                raise ValueError(f"unpaired seeds for {setting} {rep}/R0")
            ratio = statistics.median(normalized.values()) / statistics.median(baseline.values())
            paired = statistics.median(normalized[s] / baseline[s] for s in baseline)
            result.append((*setting, rep, ratio, paired))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", help="perf.csv produced by perf_measure.sh")
    args = parser.parse_args()
    try:
        rows = read_rows(args.csv)
        fitted = fit(rows)
        ratios = hardware_ratios(rows)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(f"Runs: {fitted['n']}; ordinary least squares, no intercept")
    print(f"hw_fp_ops ~= {fitted['a']:.9g} * (flops - elem_calls) + {fitted['b']:.9g} * elem_calls")
    print(f"--hw-flop-weights {fitted['a']:.9g},{fitted['b']:.9g}")
    print(f"R^2 (centered): {fitted['r2']:.9f}; RMSE: {fitted['rmse']:.6g} FP ops")
    print(f"Median absolute relative error: {100 * fitted['median_relative_error']:.4f} %; "
          f"max: {100 * fitted['max_relative_error']:.4f} %")
    print("\nHardware norm/R0 ratios (generation/horizon as recorded in the CSV):")
    print("model,problem,alg,rep,ratio_of_medians,median_paired_ratio")
    for model, problem, alg, rep, ratio, paired in ratios:
        print(f"{model},{problem},{alg},{rep},{ratio:.6f},{paired:.6f}")


if __name__ == "__main__":
    main()
