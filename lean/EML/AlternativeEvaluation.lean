import EML.DomainInvariance
import EML.Smoothness

namespace EML

theorem contDiffAt_abs_of_nonzero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ k g x) (h0 : g x ≠ 0) :
    ContDiffAt ℝ k (fun y => |g y|) x := by
  rcases lt_or_gt_of_ne h0 with hn | hp
  · apply hg.neg.congr_of_eventuallyEq
    exact (hg.continuousAt.eventually (gt_mem_nhds hn)).mono (fun y hy => abs_of_neg hy)
  · apply hg.congr_of_eventuallyEq
    exact (hg.continuousAt.eventually (lt_mem_nhds hp)).mono (fun y hy => abs_of_pos hy)

/-- The double-absolute EML gate applies absolute value to its right operand and its outer logarithm argument. -/
noncomputable def evalAbsolute {m n : ℕ} (G : Graph m n) (θ : Params m)
    (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  let u := match h : G.left i with
    | .inl k => x k
    | .inr j => evalAbsolute G θ x j
  let v := match h : G.right i with
    | .inl k => x k
    | .inr j => evalAbsolute G θ x j
  θ i a * Real.exp (θ i b * u + θ i c) + θ i d * Real.log |θ i e * |v| + θ i f|
termination_by i.val
decreasing_by
  · exact G.left_before _ _ h
  · exact G.right_before _ _ h

noncomputable def operandAbsolute {m n : ℕ} (G : Graph m n) (θ : Params m)
    (x : Fin n → ℝ) : Sum (Fin n) (Fin m) → ℝ
  | .inl k => x k
  | .inr j => evalAbsolute G θ x j

noncomputable def logArgAbsolute {m n : ℕ} (G : Graph m n) (θ : Params m)
    (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  θ i e * |operandAbsolute G θ x (G.right i)| + θ i f

theorem evalAbsolute_eq {m n : ℕ} (G : Graph m n) (θ : Params m)
    (x : Fin n → ℝ) (i : Fin m) : evalAbsolute G θ x i =
      θ i a * Real.exp (θ i b * operandAbsolute G θ x (G.left i) + θ i c) +
      θ i d * Real.log |logArgAbsolute G θ x i| := by
  rw [evalAbsolute]
  simp only [operandAbsolute, logArgAbsolute]
  cases G.left i <;> cases G.right i <;> rfl

theorem evalAbsolute_X {m n : ℕ} (G : Graph m n) (θ : Params m)
    (x : Fin n → ℝ) (i : Fin m) (t : ℝ) (j : Fin m) :
    evalAbsolute G (X θ i t) x j = evalAbsolute G θ x j := by
  induction j using (measure (fun j : Fin m => j.val)).wf.induction with
  | h j ih =>
    have hu : operandAbsolute G (X θ i t) x (G.left j) = operandAbsolute G θ x (G.left j) := by
      cases hj : G.left j with
      | inl k => rfl
      | inr k => exact ih k (G.left_before j k hj)
    have hv : operandAbsolute G (X θ i t) x (G.right j) = operandAbsolute G θ x (G.right j) := by
      cases hj : G.right j with
      | inl k => rfl
      | inr k => exact ih k (G.right_before j k hj)
    rw [evalAbsolute_eq, evalAbsolute_eq]
    simp only [X_a, X_b, X_c, X_d, logArgAbsolute, X_e, X_f, hu, hv]
    split_ifs
    · rw [← add_assoc, Real.exp_add]
      have hcancel : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      calc
        _ = θ j a * Real.exp (θ j b * operandAbsolute G θ x (G.left j) + θ j c) *
            (Real.exp (-t) * Real.exp t) + θ j d *
              Real.log |θ j e * |operandAbsolute G θ x (G.right j)| + θ j f| := by ring
        _ = _ := by rw [hcancel]; ring
    · rfl

theorem evalAbsolute_Zscale {m n : ℕ} (G : Graph m n) (θ : Params m)
    (x : Fin n → ℝ) (i : Fin m) {s : ℝ} (hs : 0 < s) (j : Fin m) :
    evalAbsolute G (Zscale G θ i s) x j =
      if j = i then s * evalAbsolute G θ x j else evalAbsolute G θ x j := by
  induction j using (measure (fun j : Fin m => j.val)).wf.induction with
  | h j ih =>
    have hu : operandAbsolute G (Zscale G θ i s) x (G.left j) =
        if G.left j = Sum.inr i then s * operandAbsolute G θ x (G.left j)
        else operandAbsolute G θ x (G.left j) := by
      cases hj : G.left j with
      | inl k => simp [operandAbsolute]
      | inr k => simpa [operandAbsolute] using ih k (G.left_before j k hj)
    have hv : operandAbsolute G (Zscale G θ i s) x (G.right j) =
        if G.right j = Sum.inr i then s * operandAbsolute G θ x (G.right j)
        else operandAbsolute G θ x (G.right j) := by
      cases hj : G.right j with
      | inl k => simp [operandAbsolute]
      | inr k => simpa [operandAbsolute] using ih k (G.right_before j k hj)
    have hc : Zscale G θ i s j b * operandAbsolute G (Zscale G θ i s) x (G.left j) +
        Zscale G θ i s j c = θ j b * operandAbsolute G θ x (G.left j) + θ j c := by
      simp only [Zscale_b, Zscale_c, hu]
      split_ifs <;> field_simp [hs.ne'] <;> ring
    have hb : logArgAbsolute G (Zscale G θ i s) x j = logArgAbsolute G θ x j := by
      simp only [logArgAbsolute, Zscale_e, Zscale_f, hv]
      split_ifs <;> simp only [abs_mul, abs_of_pos hs] <;> field_simp [hs.ne'] <;> ring
    rw [evalAbsolute_eq]
    simp only [Zscale_a, Zscale_d, hc, hb]
    split_ifs <;> rw [evalAbsolute_eq] <;> ring

noncomputable def outputsAbsolute {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) : Fin N → G.exposed → ℝ :=
  fun s i => evalAbsolute G θ (data s) i

theorem outputsAbsolute_X {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ) :
    outputsAbsolute G data (X θ i t) = outputsAbsolute G data θ := by
  funext s j
  exact evalAbsolute_X G θ (data s) i t j

theorem outputsAbsolute_Zscale {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) {s : ℝ}
    (hs : 0 < s) (hi : i ∉ G.exposed) :
    outputsAbsolute G data (Zscale G θ i s) = outputsAbsolute G data θ := by
  funext r j
  have hji : (j : Fin m) ≠ i := by
    intro he
    exact hi (he ▸ j.property)
  exact (evalAbsolute_Zscale G θ (data r) i hs j).trans (by simp [hji, outputsAbsolute])

def absoluteRegular {m n : ℕ} (G : Graph m n) (θ : Params m) (x : Fin n → ℝ) : Prop :=
  ∀ i, operandAbsolute G θ x (G.right i) ≠ 0 ∧ logArgAbsolute G θ x i ≠ 0

theorem evalAbsolute_contDiffAt {m n : ℕ} {k : WithTop ℕ∞} (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (hp : absoluteRegular G θ x) (i : Fin m) :
    ContDiffAt ℝ k (fun θ' => evalAbsolute G θ' x i) θ := by
  have hcoord (j : Fin m) (r : Fin 6) : ContDiffAt ℝ k (fun θ' : Params m => θ' j r) θ :=
    (contDiff_apply_apply ℝ ℝ j r).contDiffAt
  induction i using (measure (fun i : Fin m => i.val)).wf.induction with
  | h i ih =>
    have hu : ContDiffAt ℝ k (fun θ' => operandAbsolute G θ' x (G.left i)) θ := by
      cases hi : G.left i with
      | inl r => exact contDiffAt_const
      | inr j => exact ih j (G.left_before i j hi)
    have hv : ContDiffAt ℝ k (fun θ' => operandAbsolute G θ' x (G.right i)) θ := by
      cases hi : G.right i with
      | inl r => exact contDiffAt_const
      | inr j => exact ih j (G.right_before i j hi)
    have hb := ((hcoord i e).mul (contDiffAt_abs_of_nonzero hv (hp i).1)).add (hcoord i f)
    have hc := ((hcoord i b).mul hu).add (hcoord i c)
    have ht := ((hcoord i a).mul hc.exp).add
      ((hcoord i d).mul ((contDiffAt_abs_of_nonzero hb (hp i).2).log (abs_ne_zero.mpr (hp i).2)))
    have heq : (fun θ' => evalAbsolute G θ' x i) = fun θ' =>
        θ' i a * Real.exp (θ' i b * operandAbsolute G θ' x (G.left i) + θ' i c) +
        θ' i d * Real.log |θ' i e * |operandAbsolute G θ' x (G.right i)| + θ' i f| := by
      funext θ'
      exact evalAbsolute_eq G θ' x i
    rw [heq]
    exact ht

end EML
