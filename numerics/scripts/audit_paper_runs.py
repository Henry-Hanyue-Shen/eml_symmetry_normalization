"""Adapt the original NPZ runs for eml-analyze and compare all retained CSV cells.

Requires NumPy. Converts NPZ arrays to JSON for the Rust analyzer.
"""
import os
for name in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[name] = '1'
import argparse
import csv
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile
import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def convert(source, destination):
    count = 0
    for path in sorted(source.glob('*.npz')):
        with np.load(path, allow_pickle=False) as z:
            if 'final_X' not in z.files or 'checkpoint_F' not in z.files:
                raise ValueError('Raw arrays are omitted from the compact archive. Follow data/README.md to regenerate them, then use --raw-dir.')
            m = json.loads(str(z['metadata']))
            r = {k: m[k] for k in ('schema', 'model', 'problem', 'rep', 'alg',
                 'seed', 'generations', 'dimension', 'n_obj', 'n_eval',
                 'wall_seconds', 'nonfinite_evaluations')}
            r.update(source_fingerprint='python-sha256-' + m['source_sha256'],
                     rng='original-python-numpy-' + m['numpy'] + '-pymoo-' + m['pymoo'],
                     exp_overflow_evaluations=m['exp_clipped_evaluations'])
            r['population'] = [dict(x=x.tolist(), f=f.tolist(), g=float(g),
                numeric_ok=bool(ok), overflow=bool(overflow))
                for x, f, g, ok, overflow in zip(z['final_X'], z['population_F'],
                    z['population_G'].reshape(-1), z['population_numeric_ok'].reshape(-1),
                    z['population_exp_clipped'].reshape(-1))]
            r['final_front'] = z['final_F'].tolist()
            offsets = z['checkpoint_offsets']
            r['checkpoints'] = [dict(generation=int(g), evaluations=int(e),
                seconds=float(s), feasible_count=int(n),
                front=z['checkpoint_F'][offsets[i]:offsets[i + 1]].tolist())
                for i, (g, e, s, n) in enumerate(zip(z['checkpoint_generations'],
                    z['checkpoint_evaluations'], z['checkpoint_seconds'],
                    z['checkpoint_feasible_counts']))]
            assert sum(p['g'] <= 0 for p in r['population']) == m['feasible_final_count']
            (destination / (path.stem + '.json')).write_text(
                json.dumps(r, separators=(',', ':'), allow_nan=False) + '\n')
        count += 1
    if count != 1176:
        raise ValueError(f'Expected 1176 paper runs, found {count}')
    return count


def compare(expected, actual):
    expected_files = sorted(p.relative_to(expected) for p in expected.rglob('*.csv'))
    actual_files = sorted(p.relative_to(actual) for p in actual.rglob('*.csv'))
    assert expected_files == actual_files and len(expected_files) == 27
    reports = []
    failures = []
    for rel in expected_files:
        with (expected / rel).open(newline='') as f:
            a = list(csv.reader(f))
        with (actual / rel).open(newline='') as f:
            b = list(csv.reader(f))
        assert a[0] == b[0] and len(a) == len(b), str(rel)
        numeric = text = 0
        worst = 0.0
        for lineno, (arow, brow) in enumerate(zip(a[1:], b[1:]), 2):
            assert len(arow) == len(brow), (str(rel), lineno)
            for column, av, bv in zip(a[0], arow, brow):
                try:
                    x, y = float(av), float(bv)
                except ValueError:
                    text += 1
                    good = av == bv
                else:
                    numeric += 1
                    if math.isfinite(x) and math.isfinite(y):
                        error = abs(x - y) / max(1., abs(x))
                        worst = max(worst, error)
                        good = abs(x - y) <= 1e-12 + 1e-12 * abs(x)
                    else:
                        good = x == y or (math.isnan(x) and math.isnan(y))
                if not good:
                    failures.append(dict(file=rel.as_posix(), line=lineno,
                        column=column, python=av, rust=bv))
        reports.append(dict(file=rel.as_posix(), rows=len(a)-1, numeric_cells=numeric,
            text_cells=text, max_scaled_error=worst,
            original_sha256=hashlib.sha256((expected / rel).read_bytes()).hexdigest()))
    return dict(passed=not failures, matched_csv_files=len(reports),
        numeric_cells=sum(r['numeric_cells'] for r in reports),
        text_cells=sum(r['text_cells'] for r in reports),
        tolerance='abs(error) <= 1e-12 + 1e-12 * abs(original); NaN/inf matched explicitly',
        files=reports, failures=failures)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, default=ROOT.parent / 'data/original_runs')
    parser.add_argument('--raw-dir', type=Path, help='Restored or full original NPZ directory')
    parser.add_argument('--out', type=Path, required=True,
                        help='New output directory; existing contents are never overwritten')
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    tmp = Path(tempfile.mkdtemp(prefix='eml-python-runs-'))
    runs = convert(args.raw_dir or args.data / 'experiment_v2/raw', tmp)
    print(f'Converted {runs} original runs.', flush=True)
    with (out / 'analyze.log').open('w') as log:
        subprocess.run([str(ROOT / 'target/release/eml-analyze'),
            '--raw-dir', str(tmp), '--out', str(out / 'analysis')],
            stdout=log, stderr=subprocess.STDOUT, check=True)
    report = compare(args.data / 'experiment_v2', out / 'analysis')
    report.update(runs=runs, source='data/experiment_v2/raw',
                  implementation='eml-analyze on losslessly converted original NPZ runs')
    (out / 'audit.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('files', 'failures')}, indent=2))
    if not report['passed']:
        print(json.dumps(report['failures'][:20], indent=2))
        raise SystemExit(1)


if __name__ == '__main__':
    main()
