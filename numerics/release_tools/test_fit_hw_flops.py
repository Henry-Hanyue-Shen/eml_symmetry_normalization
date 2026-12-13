import tempfile
import unittest
from pathlib import Path

from fit_hw_flops import fit, hardware_ratios, read_rows


class FitTests(unittest.TestCase):
    def test_known_weights_and_quality(self):
        rows = [dict(sw_flops=x + z, sw_elem_calls=z, hw_fp_ops=2 * x + 17 * z)
                for x, z in [(100, 10), (200, 10), (100, 50), (400, 80)]]
        result = fit(rows)
        self.assertAlmostEqual(result["a"], 2)
        self.assertAlmostEqual(result["b"], 17)
        self.assertAlmostEqual(result["r2"], 1)
        self.assertLess(result["max_relative_error"], 1e-14)
        # Residual orthogonality verifies the fit with noise as well.
        rows[0]["hw_fp_ops"] += 20
        result = fit(rows)
        residuals = [r["hw_fp_ops"] - result["a"] * (r["sw_flops"] - r["sw_elem_calls"])
                     - result["b"] * r["sw_elem_calls"] for r in rows]
        for key in ("sw_flops", "sw_elem_calls"):
            self.assertAlmostEqual(sum(e * r[key] for e, r in zip(residuals, rows)), 0, places=6)
        self.assertLess(result["r2"], 1)

    def test_unidentifiable_fit(self):
        for rows in ([], [dict(sw_flops=20, sw_elem_calls=10, hw_fp_ops=30)] * 2):
            with self.assertRaises(ValueError):
                fit(rows)

    def test_ratio_definitions_and_seed_pairing(self):
        rows = [dict(model="poslog", problem="P2", alg="nsga2", rep=rep,
                     seed=seed, hw_fp_ops=value)
                for rep, values in [("R0", [10, 20, 100]), ("RXYZ", [30, 10, 40])]
                for seed, value in enumerate(values)]
        self.assertEqual(hardware_ratios(rows)[0][-2:], (1.5, 0.5))
        with self.assertRaises(ValueError):
            hardware_ratios(rows[:-1])

    def test_rejects_invalid_csv(self):
        header = "model,problem,alg,rep,seed,hw_fp_ops,sw_flops,sw_elem_calls\n"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "perf.csv"
            for counts in ("nan,20,10", "0,20,10", "30,10,20", "<not counted>,20,10"):
                path.write_text(header + f"poslog,P2,nsga2,R0,0,{counts}\n")
                with self.assertRaises(ValueError):
                    read_rows(path)


if __name__ == "__main__":
    unittest.main()
