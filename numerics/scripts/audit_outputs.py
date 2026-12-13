"""Independently audit Rust outputs with the original Python implementation.
Converts only the Rust smoke archives to temporary NPZ to reuse analyze.py.
Does not launch any optimization runs.
"""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[k]='1'
import sys, json, csv, tempfile, time
from pathlib import Path
sys.dont_write_bytecode=True
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent/'data/original_runs/original_python/experiment'))
from src.problems import PROBLEMS, objectives_theta
from src.representations import Representation
from src.metrics import nondominated
from analyze import analyze

start=time.perf_counter()
raw=ROOT/'results/smoke/raw'; report=ROOT/'results/smoke/analysis'
runs=[json.loads(p.read_text()) for p in sorted(raw.glob('*.json'))]
assert len(runs)==112
evaluations=0; worst=0.
with tempfile.TemporaryDirectory(prefix='eml-python-audit-',dir='/tmp') as tmp:
    tmp=Path(tmp); converted=tmp/'raw'; converted.mkdir()
    for r in runs:
        m=r['n_obj']; pop=r['population']; spec=PROBLEMS[r['problem']]
        rep=Representation(spec.graph,r['rep'])
        X=np.array([p['x'] for p in pop]); savedF=np.array([p['f'] for p in pop]); savedG=np.array([p['g'] for p in pop])
        assert ((X>=rep.xl)&(X<=rep.xu)).all()
        F,ev=objectives_theta(rep.decode(X),spec,r['model'])
        np.testing.assert_allclose(savedF,F,rtol=1e-12,atol=1e-12)
        np.testing.assert_allclose(savedG,ev.g,rtol=1e-12,atol=1e-12)
        worst=max(worst,float(np.max(np.abs(savedF-F)/np.maximum(1.,np.abs(F)))))
        np.testing.assert_array_equal([p['numeric_ok'] for p in pop],ev.finite)
        np.testing.assert_array_equal([p['overflow'] for p in pop],ev.clipped)
        front=np.array(r['final_front']).reshape(-1,m)
        np.testing.assert_array_equal(front,nondominated(savedF[savedG<=0]))
        expected_n=91 if m==3 else 100
        assert len(pop)==expected_n and r['n_eval']==20*expected_n
        assert [c['generation'] for c in r['checkpoints']]==[10,20]
        assert [c['evaluations'] for c in r['checkpoints']]==[10*expected_n,20*expected_n]
        evaluations+=r['n_eval']
        meta={k:r[k] for k in ('model','problem','rep','alg','seed','generations','dimension','n_obj','n_eval','wall_seconds','nonfinite_evaluations')}
        meta.update(schema=1,source_sha256=r['source_fingerprint'],numpy=np.__version__,scipy='audit',pymoo='0.6.2',feasible_final=bool((savedG<=0).any()),feasible_final_count=int((savedG<=0).sum()),exp_clipped_evaluations=r['exp_overflow_evaluations'])
        cps=[np.array(c['front']).reshape(-1,m) for c in r['checkpoints']]
        name=f"{r['model']}_{r['problem']}_{r['rep']}_{r['alg']}_s{r['seed']:02d}_g020.npz"
        np.savez(converted/name,metadata=json.dumps(meta),final_F=front,checkpoint_F=np.concatenate(cps),checkpoint_offsets=np.r_[0,np.cumsum([len(c) for c in cps])],checkpoint_generations=[10,20],checkpoint_evaluations=[c['evaluations'] for c in r['checkpoints']])
    python_report=tmp/'report'; analyze(converted,python_report)
    checked_csvs=0; checked_values=0
    for p in sorted(python_report.rglob('*.csv')):
        other=report/p.relative_to(python_report)
        with p.open() as f: py=list(csv.DictReader(f)); header=next(csv.reader(p.open()))
        with other.open() as f: rust=list(csv.DictReader(f)); rust_header=next(csv.reader(other.open()))
        assert header==rust_header,(p,header,rust_header)
        assert len(py)==len(rust),(p,len(py),len(rust))
        for a,b in zip(py,rust):
            for k in a:
                try: x,y=float(a[k]),float(b[k])
                except ValueError: assert a[k]==b[k],(p,k,a[k],b[k]); continue
                np.testing.assert_allclose(y,x,rtol=1e-12,atol=1e-12,err_msg=f'{p.name}:{k}')
                checked_values+=1
        checked_csvs+=1
assert evaluations==218960
sys.path.insert(0,str(ROOT.parent/'data/original_runs/original_python/bernstein'))
import verify
bounds=[]
for p in sorted((ROOT/'results/bernstein').glob('bound_*.json')):
    golden=ROOT.parent/'data/original_runs/bernstein_bounds'/p.name
    assert json.loads(p.read_text())==json.loads(golden.read_text()),p.name
    assert verify.verify_file(p)['passed']
    bounds.append(p.name)
assert len(bounds)>=6
rust_summary=json.loads((ROOT/'results/bernstein/results.json').read_text())
python_summary=json.loads((ROOT.parent/'data/original_runs/original_python/bernstein/results.json').read_text())
if len(bounds)==15:
    assert rust_summary==python_summary, 'Bernstein summary JSON differs'
result=dict(passed=True,runs=len(runs),evaluations=evaluations,maximum_population_objective_scaled_error=worst,matched_csv_files=checked_csvs,matched_numeric_cells=checked_values,exact_bound_matches=bounds,seconds=time.perf_counter()-start)
(ROOT/'results/python_audit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
