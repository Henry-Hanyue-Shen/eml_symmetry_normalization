import SymmetryQuotient

namespace KAEML
open EML
variable {m n : ℕ}

theorem affine_exp_cancel (b u c r z s : ℝ) :
    Real.exp (-z)*b*(Real.exp z*(u+s)) + (c+r-b*s) = b*u+c+r := by
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

theorem affine_log_cancel (e v f l z s : ℝ) :
    Real.exp (l-z)*e*(Real.exp z*(v+s)) + Real.exp l*(f-e*s) =
      Real.exp l*(e*v+f) := by
  rw [Real.exp_sub]
  field_simp [Real.exp_ne_zero]
  <;> ring

theorem eval_act (G : Graph m n) (g : Symmetry m) (θ : Params m) (x : Fin n → ℝ)
    (hp : ∀ i, 0 < logArg G θ x i) (i : Fin m) :
    eval G (act G g θ) x i = Real.exp (g i 2) * (eval G θ x i + θ i d * g i 1) := by
  induction i using (measure (fun i : Fin m => i.val)).wf.induction with
  | h i ih =>
    have hu : operand G (act G g θ) x (G.left i) =
        Real.exp (pick (G.left i) (fun j => g j 2)) *
          (operand G θ x (G.left i) + pick (G.left i) (fun j => θ j d * g j 1)) := by
      cases hv : G.left i with
      | inl j => simp [operandWith, pick]
      | inr j => exact ih j (G.left_before i j hv)
    have hv : operand G (act G g θ) x (G.right i) =
        Real.exp (pick (G.right i) (fun j => g j 2)) *
          (operand G θ x (G.right i) + pick (G.right i) (fun j => θ j d * g j 1)) := by
      cases hv : G.right i with
      | inl j => simp [operandWith, pick]
      | inr j => exact ih j (G.right_before i j hv)
    have hc : act G g θ i b * operand G (act G g θ) x (G.left i) + act G g θ i c =
        θ i b * operand G θ x (G.left i) + θ i c + g i 0 := by
      rw [act_b, act_c, hu]
      exact affine_exp_cancel _ _ _ _ _ _
    have hb : logArg G (act G g θ) x i = Real.exp (g i 1) * logArg G θ x i := by
      simp only [logArgWith, act_e, act_f, hv]
      exact affine_log_cancel _ _ _ _ _ _
    change evalWith Real.log G (act G g θ) x i = _
    dsimp only [logArg] at hb
    rw [evalWith_eq, hc, hb, act_a, act_d,
      Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (hp i)), Real.log_exp]
    rw [Real.exp_add, Real.exp_sub]
    rw [show eval G θ x i = θ i a * Real.exp (θ i b * operand G θ x (G.left i) + θ i c) +
      θ i d * Real.log (logArg G θ x i) from evalWith_eq Real.log G θ x i]
    field_simp [Real.exp_ne_zero]
    <;> ring

theorem logArg_act (G : Graph m n) (g : Symmetry m) (θ : Params m) (x : Fin n → ℝ)
    (hp : ∀ i, 0 < logArg G θ x i) (i : Fin m) :
    logArg G (act G g θ) x i = Real.exp (g i 1) * logArg G θ x i := by
  have hv : operand G (act G g θ) x (G.right i) =
      Real.exp (pick (G.right i) (fun j => g j 2)) *
        (operand G θ x (G.right i) + pick (G.right i) (fun j => θ j d * g j 1)) := by
    cases hv : G.right i with
    | inl j => simp [operandWith, pick]
    | inr j => exact eval_act G g θ x hp j
  simp only [logArgWith, act_e, act_f, hv]
  exact affine_log_cancel _ _ _ _ _ _

theorem act_validOn (G : Graph m n) (D : Set (Fin n → ℝ)) (g : Symmetry m)
    (θ : Params m) (hp : ValidOn G D θ) : ValidOn G D (act G g θ) := by
  intro x hx i
  rw [logArg_act G g θ x (hp x hx)]
  exact mul_pos (Real.exp_pos _) (hp x hx i)

theorem act_uniform_outputs (G : Graph m n) (D : Set (Fin n → ℝ)) (g : Symmetry m)
    (θ : Params m) (hg : Admissible G g) (hp : ValidOn G D θ) :
    ∀ x ∈ D, ∀ i ∈ G.exposed, eval G (act G g θ) x i = eval G θ x i := by
  intro x hx i hi
  rw [eval_act G g θ x (hp x hx)]
  simp [(hg i hi).1, (hg i hi).2]

end KAEML
