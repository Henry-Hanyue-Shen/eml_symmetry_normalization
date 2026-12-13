"""Regenerate the letter's Table 1 and Figure 1 from the archived Rust analysis."""
import argparse
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def read_csv(path):
    with path.open(newline='') as stream:
        return list(csv.DictReader(stream))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--analysis', type=Path,
                        default=ROOT.parent / 'data/original_runs/rust/budget_full_350_hw/analysis')
    parser.add_argument('--table', type=Path, default=ROOT / 'results/table1.csv')
    parser.add_argument('--figure', type=Path, default=ROOT.parent / 'data/figures/fig_hv_flops.png')
    args = parser.parse_args()
    metadata = json.loads((args.analysis / 'budget_metadata.json').read_text())
    rows = []
    for measure, label in [('hw_flops', 'FLOPs'), ('eml_calls', 'EML gate evaluations'),
                           ('cpu_seconds', 'Run time')]:
        row = {'measure': label}
        for point in ['early', 'final']:
            selected = [r for r in metadata['counts'] if r['measure'] == measure and r['budget_point'] == point]
            assert len(selected) == 2
            for field in ['settings', 'hv_higher', 'hv_lower', 'hv_equal',
                          'hv_significant_better', 'hv_significant_worse',
                          'igd_plus_significant_better', 'igd_plus_significant_worse']:
                row[point + '_' + field] = sum(r[field] for r in selected)
        rows.append(row)
    args.table.parent.mkdir(parents=True, exist_ok=True)
    with args.table.open('w', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    for row in rows:
        print(f"{row['measure']}: early {row['early_hv_higher']}/{row['early_hv_lower']}/{row['early_hv_equal']}, "
              f"significant HV/IGD+ {row['early_hv_significant_better']}/{row['early_igd_plus_significant_better']}; "
              f"final {row['final_hv_higher']}/{row['final_hv_lower']}, "
              f"significant HV/IGD+ {row['final_hv_significant_better']}/{row['final_igd_plus_significant_better']}")
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 9,
                         'axes.spines.top': False, 'axes.spines.right': False})
    costs = read_csv(args.analysis / 'cost_ratios.csv')
    fig, axes = plt.subplots(1, 2, figsize=(7.4, 3.15), sharey=True)
    styles = [('R0', 'Original (6m)', 'black', '-'),
              ('RX', 'X (5m)', 'black', '--'),
              ('RXZ', 'X, Z (4m + o)', 'black', ':'),
              ('RXYZ', 'Symmetry normalization (3m + 2o)', '0.55', '-')]
    for ax, alg, title in zip(axes, ['nsga2', 'moead'], ['NSGA-II', 'MOEA/D']):
        budget, = [float(r['final_budget']) for r in costs
                   if (r['model'], r['problem'], r['alg'], r['rep'], r['measure']) ==
                      ('poslog', 'P2', alg, 'R0', 'hw_flops')]
        curve = read_csv(args.analysis / 'curves' / f'poslog_P2_{alg}_hw_flops.csv')
        for rep, label, color, line in styles:
            selected = sorted((float(r['budget']), float(r['hv_median'])) for r in curve
                              if r['rep'] == rep and 0 < float(r['budget']) <= budget)
            x, y = zip(*selected)
            ax.step(x, y, where='post', color=color, linestyle=line,
                    linewidth=1.5 if rep == 'RXYZ' else 1.15, label=label)
        ax.set_xscale('log')
        ax.set_xlim(min(float(r['budget']) for r in curve if float(r['budget']) > 0), budget)
        ax.set_ylim(-0.025, 1.10)
        ax.set_title(title)
        ax.set_xlabel('Cumulative FLOPs')
        ax.grid(axis='y', color='0.88', linewidth=0.5)
    axes[0].set_ylabel('Median hypervolume')
    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(handles, labels, loc='lower center', ncol=2, frameon=False,
               bbox_to_anchor=(0.5, 0.00), fontsize=8)
    fig.tight_layout(rect=(0, 0.17, 1, 1))
    args.figure.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(args.figure, dpi=150, metadata={'Software': 'Matplotlib'})
    plt.close(fig)


if __name__ == '__main__':
    main()
