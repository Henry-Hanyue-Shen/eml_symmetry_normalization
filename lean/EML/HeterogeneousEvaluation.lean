import EML.DomainInvariance
import EML.Smoothness

namespace EML

noncomputable def evalFamilyWith {m n : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  let u := match h : G.left i with
    | .inl k => x k
    | .inr j => evalFamilyWith ρ G θ x j
  let v := match h : G.right i with
    | .inl k => x k
    | .inr j => evalFamilyWith ρ G θ x j
  θ i a * Real.exp (θ i b * u + θ i c) + θ i d * ρ i (θ i e * v + θ i f)
termination_by i.val
decreasing_by
  · exact G.left_before _ _ h
  · exact G.right_before _ _ h

noncomputable def operandFamilyWith {m n : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) : Sum (Fin n) (Fin m) → ℝ
  | .inl k => x k
  | .inr j => evalFamilyWith ρ G θ x j

noncomputable def logArgFamilyWith {m n : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  θ i e * operandFamilyWith ρ G θ x (G.right i) + θ i f


theorem evalFamilyWith_eq {m n : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (i : Fin m) :
    evalFamilyWith ρ G θ x i =
      θ i a * Real.exp (θ i b * operandFamilyWith ρ G θ x (G.left i) + θ i c) +
      θ i d * ρ i (logArgFamilyWith ρ G θ x i) := by
  rw [evalFamilyWith]
  simp only [operandFamilyWith, logArgFamilyWith]
  cases G.left i <;> cases G.right i <;> rfl


noncomputable def outputsFamilyWith {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) : Fin N → G.exposed → ℝ :=
  fun s i => evalFamilyWith ρ G θ (data s) i


theorem evalFamilyWith_X {m n : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (i : Fin m) (t : ℝ) (j : Fin m) :
    evalFamilyWith ρ G (X θ i t) x j = evalFamilyWith ρ G θ x j := by
  induction j using (measure (fun j : Fin m => j.val)).wf.induction with
  | h j ih =>
    have hu : operandFamilyWith ρ G (X θ i t) x (G.left j) = operandFamilyWith ρ G θ x (G.left j) := by
      cases hj : G.left j with
      | inl k => rfl
      | inr k =>
        simp only [operandFamilyWith]
        exact ih k (G.left_before j k hj)
    have hv : operandFamilyWith ρ G (X θ i t) x (G.right j) = operandFamilyWith ρ G θ x (G.right j) := by
      cases hj : G.right j with
      | inl k => rfl
      | inr k =>
        simp only [operandFamilyWith]
        exact ih k (G.right_before j k hj)
    rw [evalFamilyWith_eq, evalFamilyWith_eq]
    simp only [X_a, X_b, X_c, X_d, logArgFamilyWith, X_e, X_f, hu, hv]
    split_ifs with hji
    · rw [← add_assoc, Real.exp_add]
      have hcancel : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      calc
        _ = θ j a * Real.exp (θ j b * operandFamilyWith ρ G θ x (G.left j) + θ j c) *
            (Real.exp (-t) * Real.exp t) + θ j d * ρ j (θ j e * operandFamilyWith ρ G θ x (G.right j) + θ j f) := by ring
        _ = _ := by rw [hcancel]; ring
    · rfl


theorem evalFamilyWith_Zscale {m n : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (i : Fin m) {s : ℝ} (hs : s ≠ 0) (j : Fin m) :
    evalFamilyWith ρ G (Zscale G θ i s) x j =
      if j = i then s * evalFamilyWith ρ G θ x j else evalFamilyWith ρ G θ x j := by
  induction j using (measure (fun j : Fin m => j.val)).wf.induction with
  | h j ih =>
    have hu : operandFamilyWith ρ G (Zscale G θ i s) x (G.left j) =
        if G.left j = Sum.inr i then s * operandFamilyWith ρ G θ x (G.left j)
        else operandFamilyWith ρ G θ x (G.left j) := by
      cases hj : G.left j with
      | inl k => simp [operandFamilyWith]
      | inr k => simpa [operandFamilyWith] using ih k (G.left_before j k hj)
    have hv : operandFamilyWith ρ G (Zscale G θ i s) x (G.right j) =
        if G.right j = Sum.inr i then s * operandFamilyWith ρ G θ x (G.right j)
        else operandFamilyWith ρ G θ x (G.right j) := by
      cases hj : G.right j with
      | inl k => simp [operandFamilyWith]
      | inr k => simpa [operandFamilyWith] using ih k (G.right_before j k hj)
    have hc : Zscale G θ i s j b * operandFamilyWith ρ G (Zscale G θ i s) x (G.left j) +
        Zscale G θ i s j c = θ j b * operandFamilyWith ρ G θ x (G.left j) + θ j c := by
      simp only [Zscale_b, Zscale_c, hu]
      split_ifs <;> field_simp [hs] <;> ring
    have hb : logArgFamilyWith ρ G (Zscale G θ i s) x j = logArgFamilyWith ρ G θ x j := by
      simp only [logArgFamilyWith, Zscale_e, Zscale_f, hv]
      split_ifs <;> field_simp [hs] <;> ring
    rw [evalFamilyWith_eq]
    simp only [Zscale_a, Zscale_d, hc, hb]
    split_ifs <;> rw [evalFamilyWith_eq] <;> ring


theorem evalFamilyWith_contDiffAt {m n : ℕ} {k : WithTop ℕ∞} (ρ : Fin m → ℝ → ℝ)
    (G : Graph m n) (θ : Params m) (x : Fin n → ℝ)
    (hρ : ∀ j, ContDiffAt ℝ k (ρ j) (logArgFamilyWith ρ G θ x j)) (i : Fin m) :
    ContDiffAt ℝ k (fun θ' => evalFamilyWith ρ G θ' x i) θ := by
  have hcoord (j : Fin m) (r : Fin 6) : ContDiffAt ℝ k (fun θ' : Params m => θ' j r) θ :=
    (contDiff_apply_apply ℝ ℝ j r).contDiffAt
  induction i using (measure (fun i : Fin m => i.val)).wf.induction with
  | h i ih =>
    have hu : ContDiffAt ℝ k (fun θ' => operandFamilyWith ρ G θ' x (G.left i)) θ := by
      cases hi : G.left i with
      | inl r => exact contDiffAt_const
      | inr j => exact ih j (G.left_before i j hi)
    have hv : ContDiffAt ℝ k (fun θ' => operandFamilyWith ρ G θ' x (G.right i)) θ := by
      cases hi : G.right i with
      | inl r => exact contDiffAt_const
      | inr j => exact ih j (G.right_before i j hi)
    have hb := ((hcoord i e).mul hv).add (hcoord i f)
    have hc := ((hcoord i b).mul hu).add (hcoord i c)
    have ht := ((hcoord i a).mul hc.exp).add ((hcoord i d).mul ((hρ i).comp θ hb))
    have heq : (fun θ' => evalFamilyWith ρ G θ' x i) = fun θ' =>
        θ' i a * Real.exp (θ' i b * operandFamilyWith ρ G θ' x (G.left i) + θ' i c) +
        θ' i d * ρ i (θ' i e * operandFamilyWith ρ G θ' x (G.right i) + θ' i f) := by
      funext θ'
      exact evalFamilyWith_eq ρ G θ' x i
    rw [heq]
    exact ht

theorem logArgFamilyWith_contDiffAt {m n : ℕ} {k : WithTop ℕ∞} (ρ : Fin m → ℝ → ℝ)
    (G : Graph m n) (θ : Params m) (x : Fin n → ℝ)
    (hρ : ∀ j, ContDiffAt ℝ k (ρ j) (logArgFamilyWith ρ G θ x j)) (i : Fin m) :
    ContDiffAt ℝ k (fun θ' => logArgFamilyWith ρ G θ' x i) θ := by
  have hv : ContDiffAt ℝ k (fun θ' => operandFamilyWith ρ G θ' x (G.right i)) θ := by
    cases G.right i with
    | inl r => exact contDiffAt_const
    | inr j => exact evalFamilyWith_contDiffAt ρ G θ x hρ j
  exact ((contDiff_apply_apply ℝ ℝ i e).contDiffAt.mul hv).add
    (contDiff_apply_apply ℝ ℝ i f).contDiffAt


theorem outputsFamilyWith_X {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ) :
    outputsFamilyWith ρ G data (X θ i t) = outputsFamilyWith ρ G data θ := by
  funext s j
  exact evalFamilyWith_X ρ G θ (data s) i t j


theorem outputsFamilyWith_Zscale {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) {s : ℝ}
    (hs : s ≠ 0) (hi : i ∉ G.exposed) :
    outputsFamilyWith ρ G data (Zscale G θ i s) = outputsFamilyWith ρ G data θ := by
  funext r j
  have hji : (j : Fin m) ≠ i := by
    intro he
    exact hi (he ▸ j.property)
  exact (evalFamilyWith_Zscale ρ G θ (data r) i hs j).trans (by simp [hji, outputsFamilyWith])

theorem outputsFamilyWith_Z {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ)
    (hi : i ∉ G.exposed) : outputsFamilyWith ρ G data (Z G θ i t) = outputsFamilyWith ρ G data θ :=
  outputsFamilyWith_Zscale ρ G data θ i (Real.exp_ne_zero t) hi


theorem outputsFamilyWith_contDiffAt {m n N : ℕ} {k : WithTop ℕ∞}
    (ρ : Fin m → ℝ → ℝ) (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (θ : Params m) (hρ : ∀ s j, ContDiffAt ℝ k (ρ j) (logArgFamilyWith ρ G θ (data s) j)) :
    ContDiffAt ℝ k (outputsFamilyWith ρ G data) θ := by
  apply contDiffAt_pi.mpr
  intro s
  apply contDiffAt_pi.mpr
  intro j
  exact evalFamilyWith_contDiffAt ρ G θ (data s) (hρ s) j

theorem outputsFamilyWith_contDiff {m n N : ℕ} {k : WithTop ℕ∞}
    (ρ : Fin m → ℝ → ℝ) (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (hρ : ∀ j, ContDiff ℝ k (ρ j)) : ContDiff ℝ k (outputsFamilyWith ρ G data) :=
  contDiff_iff_contDiffAt.mpr (fun θ => outputsFamilyWith_contDiffAt ρ G data θ
    (fun _ j => (hρ j).contDiffAt))

end EML
