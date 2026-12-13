"""Generate independent fixtures using the archived Python/pymoo programs.
Use the recorded package versions and BLAS thread limits of 1.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key] = '1'
import sys, json, hashlib
from pathlib import Path
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT.parent / 'data/original_runs/original_python/experiment'
sys.path.insert(0, str(SOURCE))
import numpy as np
from src.graphs import GRAPHS
from src.model import evaluate_theta, normalize
from src.problems import PROBLEMS, objectives_theta, EMLProblem
from src.representations import Representation, valid_representations
from analyze import indicators
from src.metrics import quartiles, holm
from scipy.stats import mannwhitneyu
from pymoo.util.ref_dirs import get_reference_directions
from pymoo.operators.crossover.sbx import cross_sbx
from pymoo.operators.mutation.pm import mut_pm
from pymoo.operators.survival.rank_and_crowding.metrics import get_crowding_function
from pymoo.util.nds.non_dominated_sorting import NonDominatedSorting

def clean(v):
    if isinstance(v, np.ndarray): return clean(v.tolist())
    if isinstance(v, (np.floating, float)) and not np.isfinite(v): return str(float(v))
    if isinstance(v, np.generic): return v.item()
    if isinstance(v, dict): return {k:clean(x) for k,x in v.items()}
    if isinstance(v, (tuple,list)): return [clean(x) for x in v]
    return v

rng = np.random.default_rng(20261213)
cases = []
for graph in GRAPHS.values():
    for model in ('poslog','stab'):
        accepted = 0
        while accepted < 200:
            t = rng.uniform(-.25,.25,(graph.m,6))
            t[:,(0,3)] = rng.choice((-1.,1.),(graph.m,2))*rng.uniform(.05,.7,(graph.m,2))
            t[:,5] = rng.uniform(.8,1.6,graph.m)
            if np.any(np.abs(t[:,(0,1,3,4)]) < 1e-4): continue
            ev = evaluate_theta(t.reshape(-1),graph,model)
            if not ev.finite.all() or (model=='poslog' and (ev.g>0).any()): continue
            mapped = normalize(t.reshape(-1),graph,model).reshape(graph.m,6)
            objectives = {p.name: objectives_theta(t.reshape(-1),p,model)[0][0] for p in PROBLEMS.values() if p.graph.name==graph.name}
            cases.append(dict(graph=graph.name,model=model,theta=t,y=ev.y[0],g=ev.g[0],normalized=mapped,objectives=objectives))
            accepted += 1

decoded=[]
for model in ('poslog','stab'):
    for problem,spec in PROBLEMS.items():
        for rep in valid_representations(model):
            r=Representation(spec.graph,rep)
            for x in rng.uniform(r.xl,r.xu,(25,r.n_var)):
                theta=r.decode(x)
                f,ev=objectives_theta(theta,spec,model)
                fit={alg: EMLProblem(model,problem,rep,alg).evaluate(x,return_as_dictionary=True)['F'] for alg in ('nsga2','moead')}
                decoded.append(dict(model=model,problem=problem,rep=rep,x=x,theta=theta.reshape(-1,6),f=f[0],g=ev.g[0],finite=ev.finite[0],overflow=ev.clipped[0],fit=fit))

class Draws:
    def __init__(self,seq): self.seq=iter(seq)
    def random(self,shape): return np.full(shape,next(self.seq))

sbx=[]; pm=[]
for _ in range(100):
    b=float(rng.choice([3.,np.pi])); a,c=rng.uniform(-b,b,2); u=rng.random(); swap=bool(rng.integers(2)); eta=float(rng.choice([15.,20.]))
    out=cross_sbx(np.array([[[a]],[[c]]]),np.array([-b]),np.array([b]),np.array([[eta]]),np.array([[.5]]),np.array([[.5]]),random_state=Draws([0.,u,0. if swap else 1.]))
    sbx.append(dict(a=a,b=c,bound=b,eta=eta,u=u,swap=swap,expected=out[:,0,0]))
    out=mut_pm(np.array([[a]]),np.array([-b]),np.array([b]),np.array([20.]),np.array([1.]),False,random_state=Draws([0.,u]))
    pm.append(dict(x=a,bound=b,u=u,expected=out[0,0]))

metric=[]
for m in (2,3):
    for _ in range(30):
        f=rng.uniform(-.3,1.6,(20,m)); ref=rng.uniform(0.,1.,(30,m))
        hv,igd=indicators(f,np.zeros(m),np.ones(m),ref)
        metric.append(dict(f=f,reference=ref,hv=hv,igd=igd,crowding=get_crowding_function('cd').do(f),fronts=NonDominatedSorting().do(f)))
stats=[]
for _ in range(100):
    x=rng.integers(0,10,int(rng.integers(2,25))).astype(float); y=rng.integers(0,10,int(rng.integers(2,25))).astype(float)
    if rng.random()<.3: x[-1]=np.inf
    test=mannwhitneyu(x,y,alternative='two-sided',method='asymptotic',use_continuity=True)
    stats.append(dict(x=x,y=y,u=test.statistic,p=test.pvalue,quartiles=quartiles(x)))
payload=dict(cases=cases,decoded=decoded,directions={str(m):get_reference_directions('das-dennis',m,n_partitions=99 if m==2 else 12) for m in (2,3)},sbx=sbx,pm=pm,metrics=metric,statistics=stats,source_hashes={str(p.relative_to(SOURCE)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted((SOURCE/'src').glob('*.py'))})
path=ROOT/'tests/fixtures/python.json'
path.parent.mkdir(parents=True,exist_ok=True)
path.write_text(json.dumps(clean(payload),separators=(',',':'),allow_nan=False)+'\n')
print(f'{path}: {len(cases)} accepted normalization cases, {len(decoded)} decoded cases, 200 variation cases, 60 indicators/crowding/front cases, 100 statistics cases')
