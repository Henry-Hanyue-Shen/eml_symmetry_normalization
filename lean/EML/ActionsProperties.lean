import EML.Actions
import Mathlib.Tactic.FinCases

namespace EML

@[simp] theorem X_active {m : ℕ} (θ : Params m) (i j : Fin m) (t : ℝ) :
    active (X θ i t) j ↔ active θ j := by
  simp only [active, X_a, X_d]
  split_ifs <;> simp [Real.exp_ne_zero]

@[simp] theorem Y_active {m n : ℕ} (G : Graph m n) (θ : Params m)
    (i j : Fin m) (t : ℝ) : active (Y G θ i t) j ↔ active θ j := by
  simp [active]

@[simp] theorem Zscale_active {m n : ℕ} (G : Graph m n) (θ : Params m)
    (i j : Fin m) {s : ℝ} (hs : s ≠ 0) :
    active (Zscale G θ i s) j ↔ active θ j := by
  simp only [active, Zscale_a, Zscale_d]
  split_ifs <;> simp [hs]

@[simp] theorem Z_active {m n : ℕ} (G : Graph m n) (θ : Params m)
    (i j : Fin m) (t : ℝ) : active (Z G θ i t) j ↔ active θ j := by
  exact Zscale_active G θ i j (Real.exp_ne_zero t)

theorem X_inverse {m : ℕ} (θ : Params m) (i : Fin m) (t : ℝ) :
    X (X θ i t) i (-t) = θ := by
  funext j k
  by_cases hj : j = i
  · subst j
    fin_cases k <;> simp [X, a, c, Real.exp_neg, Real.exp_ne_zero]
  · simp [X, hj]

theorem Y_inverse {m n : ℕ} (G : Graph m n) (θ : Params m) (i : Fin m) (t : ℝ) :
    Y G (Y G θ i t) i (-t) = θ := by
  funext j k
  by_cases hj : j = i
  · subst j
    fin_cases k <;>
      simp [Y, a, b, c, d, e, f, G.left_ne_self, G.right_ne_self, Real.exp_neg,
        Real.exp_ne_zero]
  · fin_cases k <;> simp [Y, a, b, c, d, e, f, hj, G.left_ne_self, G.right_ne_self]
    all_goals split_ifs <;> ring

theorem Zscale_inverse {m n : ℕ} (G : Graph m n) (θ : Params m)
    (i : Fin m) {s : ℝ} (hs : s ≠ 0) :
    Zscale G (Zscale G θ i s) i s⁻¹ = θ := by
  funext j k
  by_cases hj : j = i
  · subst j
    fin_cases k <;>
      simp [Zscale, a, b, c, d, e, f, G.left_ne_self, G.right_ne_self, hs]
  · fin_cases k <;> simp [Zscale, a, b, c, d, e, f, hj]
    all_goals split_ifs <;> simp [hs]

theorem Z_inverse {m n : ℕ} (G : Graph m n) (θ : Params m)
    (i : Fin m) (t : ℝ) : Z G (Z G θ i t) i (-t) = θ := by
  simpa [Z, Real.exp_neg] using Zscale_inverse G θ i (Real.exp_ne_zero t)

end EML
