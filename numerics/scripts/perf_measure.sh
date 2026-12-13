#!/bin/bash
# Hardware FLOP check for the software FLOP counts of eml-grid (user-space events only).
# Needs kernel.perf_event_paranoid <= 2. Writes results/perf_check_<time>/perf.csv and prints a summary.
cd "$(dirname "$0")/.." || exit 1
OUT=results/perf_check_$(date +%Y%m%d_%H%M%S)
mkdir -p "$OUT/runs"
echo "model,problem,alg,rep,seed,hw_fp_ops,hw_instructions,sw_flops,sw_elem_calls,eml_calls,cpu_seconds" > "$OUT/perf.csv"
for model in poslog stab; do
  for prob in P2 P4; do
    for alg in nsga2 moead; do
      if [ "$model" = poslog ]; then reps="R0 RXYZ"; else reps="R0 RXZ"; fi
      for rep in $reps; do
        for seed in 0 1 2; do
          d="$OUT/runs/${model}_${prob}_${alg}_${rep}_s${seed}"
          mkdir -p "$d"
          perf stat -x, -e fp_ret_sse_avx_ops.all:u,instructions:u -o "$d/perf.txt" \
            nice -n 10 target/release/eml-grid --model "$model" --problem "$prob" --rep "$rep" --alg "$alg" \
            --seed "$seed" --generations 200 --out "$d" > "$d/run.log" 2>&1
          hw=$(grep fp_ret "$d/perf.txt" | cut -d, -f1)
          ins=$(grep instructions "$d/perf.txt" | cut -d, -f1)
          j=$(ls "$d"/*.json 2>/dev/null | head -1)
          sw=$(python3 -c "import json,sys; d=json.load(open(sys.argv[1])); print(d['flops'], d['elem_calls'], d['eml_calls'], d['cpu_seconds'], sep=',')" "$j")
          echo "$model,$prob,$alg,$rep,$seed,$hw,$ins,$sw" >> "$OUT/perf.csv"
          echo "done $model $prob $alg $rep s$seed hw=$hw"
        done
      done
    done
  done
done
python3 - "$OUT/perf.csv" <<'PY'
import csv, sys, statistics as st
rows = list(csv.DictReader(open(sys.argv[1])))
def med(v): return st.median(v) if v else float("nan")
print("\nsetting | hw FLOP ratio norm/orig | sw FLOP ratio norm/orig | hw/sw per FLOP (orig, norm)")
keys = sorted({(r["model"], r["problem"], r["alg"]) for r in rows})
for k in keys:
    g = [r for r in rows if (r["model"], r["problem"], r["alg"]) == k]
    o = [r for r in g if r["rep"] == "R0"]; n = [r for r in g if r["rep"] != "R0"]
    try:
        hw_o = med([float(r["hw_fp_ops"]) for r in o]); hw_n = med([float(r["hw_fp_ops"]) for r in n])
        sw_o = med([float(r["sw_flops"]) for r in o]); sw_n = med([float(r["sw_flops"]) for r in n])
        print(f"{' '.join(k)} | {hw_n/hw_o:.3f} | {sw_n/sw_o:.3f} | {hw_o/sw_o:.2f}, {hw_n/sw_n:.2f}")
    except Exception as e:
        print(' '.join(k), "| missing:", e)
print("\nCSV:", sys.argv[1])
PY
