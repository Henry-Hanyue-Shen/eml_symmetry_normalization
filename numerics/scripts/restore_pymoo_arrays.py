"""Restore omitted arrays from regenerated Python runs while retaining recorded run times."""
import argparse
import json
from pathlib import Path
import numpy as np


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--recorded', type=Path, required=True)
    parser.add_argument('--regenerated', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    paths = sorted(args.recorded.glob('*.npz'))
    if len(paths) != 1176:
        raise ValueError('Expected 1176 recorded runs')
    checked = ['final_F', 'population_F', 'population_G', 'population_numeric_ok',
               'population_exp_clipped', 'checkpoint_offsets', 'checkpoint_generations',
               'checkpoint_evaluations', 'checkpoint_feasible_counts']
    for path in paths:
        with np.load(path, allow_pickle=False) as old, np.load(args.regenerated / path.name, allow_pickle=False) as new:
            a, b = json.loads(str(old['metadata'])), json.loads(str(new['metadata']))
            for key in ['model', 'problem', 'alg', 'rep', 'seed', 'generations', 'n_eval']:
                if a[key] != b[key]:
                    raise ValueError(f'{path.name}: mismatched {key}')
            for key in checked:
                np.testing.assert_allclose(old[key], new[key], rtol=1e-12, atol=1e-12,
                                           err_msg=f'{path.name}: {key}')
            arrays = {k: old[k] for k in old.files}
            arrays.update(final_X=new['final_X'], checkpoint_F=new['checkpoint_F'])
            np.savez_compressed(args.out / path.name, **arrays)
    print(f'Restored arrays for {len(paths)} runs; recorded timing and metadata retained.')


if __name__ == '__main__':
    main()
