"""Emit the paper's intermediate examples and exact arithmetic alongside the 76 Rust checks.
"""
import copy
from fractions import Fraction as F
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    checks = json.loads((ROOT / 'NUMBER_CHECKS.json').read_text())
    edges = checks['example_graph']['edges']
    initial = copy.deepcopy(checks['example_parameters'])

    def evaluate(p):
        values, log_arguments = [], []
        for (left, right), (a, b, c, d, e, f) in zip(edges, p):
            u, v = (0 if left == -1 else values[left]), (0 if right == -1 else values[right])
            z = e*v+f
            log_arguments.append(z)
            values.append(a*math.exp(b*u+c)+d*math.log(z))
        return dict(parameters=p, outputs=values, log_arguments=log_arguments)

    def x(p, i, t):
        p[i][0] *= math.exp(-t)
        p[i][2] += t

    def y(p, i, t):
        d = p[i][3]
        p[i][4] *= math.exp(t)
        p[i][5] *= math.exp(t)
        for j, (left, right) in enumerate(edges):
            if left == i:
                p[j][2] -= p[j][1]*d*t
            if right == i:
                p[j][5] -= p[j][4]*d*t

    def z(p, i, scale):
        p[i][0] *= scale
        p[i][3] *= scale
        for j, (left, right) in enumerate(edges):
            if left == i:
                p[j][1] /= scale
            if right == i:
                p[j][4] /= scale

    result = {'example1': evaluate(initial), 'example2': {}, 'separate_transformations': {}}
    p = copy.deepcopy(initial)
    for step, operation in (
            ('step1', lambda: x(p, 0, 0)),
            ('step2', lambda: y(p, 0, -math.log(2))),
            ('step3', lambda: z(p, 0, 1/5)),
            ('step4', lambda: x(p, 1, -p[1][2])),
            ('step5', lambda: x(p, 2, 0))):
        operation()
        result['example2'][step] = evaluate(copy.deepcopy(p))
    for name, operation in (('X1_log2', lambda p: x(p, 0, math.log(2))),
                             ('Y1_log2', lambda p: y(p, 0, math.log(2))),
                             ('Z1_2', lambda p: z(p, 0, 2))):
        p = copy.deepcopy(initial)
        operation(p)
        result['separate_transformations'][name] = evaluate(p)
    for case in [*result['example2'].values(), *result['separate_transformations'].values()]:
        assert all(abs(case['outputs'][i]-result['example1']['outputs'][i]) <= 1e-12 for i in (1, 2))
        assert all(v > 0 for v in case['log_arguments'])
    result['example_dimensions'] = dict(m=3, o=2, h=1, original=6*3, normalized=3*3+2*2, symmetry_directions=2*3-2+1,
        changed_parameters=8, unchanged_parameters=18-8)
    result['table1'] = dict(m=7, o=1, none=6*7, X=5*7, YZ=4*7+2, XZ=4*7+1, XY=4*7+1, XYZ=3*7+2)
    phi = lambda y: (y*y-1)**2+y/10
    r = F(2073,2048)
    lower = F(-103715923169,1030792151040)
    g = 4*r*(r*r-1)-F(1,10)
    result['section7'] = dict(
        endpoint_losses=[str(phi(F(-1,10))),str(phi(F(1,10)))],
        midpoint_average=str((phi(F(-1,10))+phi(F(1,10)))/2), midpoint_loss=str(phi(F(0))),
        candidate_y=str(-r), candidate_aq=[str(-r/2),'2'], lower=str(lower), upper=str(phi(-r)),
        gap=str(phi(-r)-lower), g=str(g), algebraic_lower_minus_lower=str(phi(-r)-g*g/4-lower),
        coefficient_counts=dict(normalized=4+1,tensor=(4+1)**2),
        figure2=[dict(y=str(y), lift=[str(y/2),'2'], objectives=[str((y-1)**2),str((y+1)**2)])
                 for y in (F(-2),F(-1),F(-3,4),F(0),F(3,4),F(1),F(2))])
    assert result['section7']['endpoint_losses'] == ['9701/10000','9901/10000']
    assert phi(-r)-lower < F(1,10**6)
    report = ROOT / 'results/paper_examples.json'
    report.parent.mkdir(parents=True, exist_ok=True)
    report.write_text(json.dumps(result, indent=2)+'\n')
    print('Paper examples and exact arithmetic passed.')


if __name__ == '__main__':
    main()
