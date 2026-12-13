import EML.Actions
import Mathlib.Tactic.FieldSimp

namespace EML

theorem evalWith_X {m n : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (i : Fin m) (t : ℝ) (j : Fin m) :
    evalWith ρ G (X θ i t) x j = evalWith ρ G θ x j := by
  induction j using (measure (fun j : Fin m => j.val)).wf.induction with
  | h j ih =>
    have hu : operandWith ρ G (X θ i t) x (G.left j) = operandWith ρ G θ x (G.left j) := by
      cases hj : G.left j with
      | inl k => rfl
      | inr k =>
        simp only [operandWith]
        exact ih k (G.left_before j k hj)
    have hv : operandWith ρ G (X θ i t) x (G.right j) = operandWith ρ G θ x (G.right j) := by
      cases hj : G.right j with
      | inl k => rfl
      | inr k =>
        simp only [operandWith]
        exact ih k (G.right_before j k hj)
    rw [evalWith_eq, evalWith_eq]
    simp only [X_a, X_b, X_c, X_d, logArgWith, X_e, X_f, hu, hv]
    split_ifs with hji
    · rw [← add_assoc, Real.exp_add]
      have hcancel : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      calc
        _ = θ j a * Real.exp (θ j b * operandWith ρ G θ x (G.left j) + θ j c) *
            (Real.exp (-t) * Real.exp t) + θ j d * ρ (θ j e * operandWith ρ G θ x (G.right j) + θ j f) := by ring
        _ = _ := by rw [hcancel]; ring
    · rfl

theorem eval_Y {m n : ℕ} (G : Graph m n) (θ : Params m)
    (x : Fin n → ℝ) (i : Fin m) (t : ℝ) (hp : 0 < logArg G θ x i) (j : Fin m) :
    eval G (Y G θ i t) x j = eval G θ x j + if j = i then θ i d * t else 0 := by
  induction j using (measure (fun j : Fin m => j.val)).wf.induction with
  | h j ih =>
    have hu : operand G (Y G θ i t) x (G.left j) = operand G θ x (G.left j) +
        if G.left j = Sum.inr i then θ i d * t else 0 := by
      cases hj : G.left j with
      | inl k => simp [operandWith]
      | inr k => simpa [operandWith] using ih k (G.left_before j k hj)
    have hv : operand G (Y G θ i t) x (G.right j) = operand G θ x (G.right j) +
        if G.right j = Sum.inr i then θ i d * t else 0 := by
      cases hj : G.right j with
      | inl k => simp [operandWith]
      | inr k => simpa [operandWith] using ih k (G.right_before j k hj)
    have hc : Y G θ i t j b * operand G (Y G θ i t) x (G.left j) + Y G θ i t j c =
        θ j b * operand G θ x (G.left j) + θ j c := by
      simp only [Y_b, Y_c, hu]
      split_ifs <;> ring
    by_cases hji : j = i
    · subst j
      have hb : logArg G (Y G θ i t) x i = Real.exp t * logArg G θ x i := by
        simp only [logArgWith, Y_e, Y_f, if_pos rfl, hv, G.right_ne_self,
          if_false, add_zero, sub_zero]
        simp only [ite_true]
        ring
      change evalWith Real.log G (Y G θ i t) x i = evalWith Real.log G θ x i + _
      dsimp only [logArg] at hb
      rw [evalWith_eq, evalWith_eq, hc, hb]
      simp only [Y_a, Y_d, if_pos rfl]
      rw [Real.log_mul (Real.exp_ne_zero t) (ne_of_gt hp), Real.log_exp]
      simp only [ite_true]
      ring
    · have hb : logArg G (Y G θ i t) x j = logArg G θ x j := by
        simp only [logArgWith, Y_e, Y_f, if_neg hji, hv]
        split_ifs <;> ring
      change evalWith Real.log G (Y G θ i t) x j = evalWith Real.log G θ x j + _
      dsimp only [logArg] at hb
      rw [evalWith_eq, evalWith_eq, hc, hb]
      simp only [Y_a, Y_d, if_neg hji, add_zero]

theorem evalWith_Zscale {m n : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (i : Fin m) {s : ℝ} (hs : s ≠ 0) (j : Fin m) :
    evalWith ρ G (Zscale G θ i s) x j =
      if j = i then s * evalWith ρ G θ x j else evalWith ρ G θ x j := by
  induction j using (measure (fun j : Fin m => j.val)).wf.induction with
  | h j ih =>
    have hu : operandWith ρ G (Zscale G θ i s) x (G.left j) =
        if G.left j = Sum.inr i then s * operandWith ρ G θ x (G.left j)
        else operandWith ρ G θ x (G.left j) := by
      cases hj : G.left j with
      | inl k => simp [operandWith]
      | inr k => simpa [operandWith] using ih k (G.left_before j k hj)
    have hv : operandWith ρ G (Zscale G θ i s) x (G.right j) =
        if G.right j = Sum.inr i then s * operandWith ρ G θ x (G.right j)
        else operandWith ρ G θ x (G.right j) := by
      cases hj : G.right j with
      | inl k => simp [operandWith]
      | inr k => simpa [operandWith] using ih k (G.right_before j k hj)
    have hc : Zscale G θ i s j b * operandWith ρ G (Zscale G θ i s) x (G.left j) +
        Zscale G θ i s j c = θ j b * operandWith ρ G θ x (G.left j) + θ j c := by
      simp only [Zscale_b, Zscale_c, hu]
      split_ifs <;> field_simp [hs] <;> ring
    have hb : logArgWith ρ G (Zscale G θ i s) x j = logArgWith ρ G θ x j := by
      simp only [logArgWith, Zscale_e, Zscale_f, hv]
      split_ifs <;> field_simp [hs] <;> ring
    rw [evalWith_eq]
    simp only [Zscale_a, Zscale_d, hc, hb]
    split_ifs <;> rw [evalWith_eq] <;> ring

end EML
