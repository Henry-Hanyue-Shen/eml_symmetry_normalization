import EML.Invariance
import EML.ActionsProperties

namespace EML

theorem logArgWith_X {m n : ℕ} (ρ : ℝ → ℝ) (G : Graph m n) (θ : Params m)
    (x : Fin n → ℝ) (i j : Fin m) (t : ℝ) :
    logArgWith ρ G (X θ i t) x j = logArgWith ρ G θ x j := by
  simp only [logArgWith, X_e, X_f]
  cases G.right j with
  | inl k => rfl
  | inr k => simp only [operandWith, evalWith_X]

theorem logArgWith_Zscale {m n : ℕ} (ρ : ℝ → ℝ) (G : Graph m n) (θ : Params m)
    (x : Fin n → ℝ) (i j : Fin m) {s : ℝ} (hs : s ≠ 0) :
    logArgWith ρ G (Zscale G θ i s) x j = logArgWith ρ G θ x j := by
  simp only [logArgWith, Zscale_e, Zscale_f]
  cases hj : G.right j with
  | inl k => simp [operandWith]
  | inr k =>
    simp only [operandWith, evalWith_Zscale ρ G θ x i hs, Sum.inr.injEq]
    split_ifs <;> field_simp [hs] <;> ring

theorem logArg_Y {m n : ℕ} (G : Graph m n) (θ : Params m)
    (x : Fin n → ℝ) (i j : Fin m) (t : ℝ) (hp : 0 < logArg G θ x i) :
    logArg G (Y G θ i t) x j =
      if j = i then Real.exp t * logArg G θ x j else logArg G θ x j := by
  have hv : operand G (Y G θ i t) x (G.right j) = operand G θ x (G.right j) +
      if G.right j = Sum.inr i then θ i d * t else 0 := by
    cases hj : G.right j with
    | inl k => simp [operandWith]
    | inr k => simpa [operandWith] using eval_Y G θ x i t hp k
  by_cases hji : j = i
  · subst j
    simp only [logArgWith, Y_e, Y_f, hv, if_pos rfl, G.right_ne_self,
      if_false, add_zero, sub_zero]
    simp only [ite_true]
    ring
  · simp only [logArgWith, Y_e, Y_f, hv, if_neg hji]
    split_ifs <;> ring

theorem positiveDomain_X_iff {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ) :
    positiveDomain G data (X θ i t) ↔ positiveDomain G data θ := by
  simp only [positiveDomain, logArg, logArgWith_X]

theorem positiveDomain_Zscale_iff {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) {s : ℝ} (hs : s ≠ 0) :
    positiveDomain G data (Zscale G θ i s) ↔ positiveDomain G data θ := by
  simp only [positiveDomain, logArg, logArgWith_Zscale Real.log G θ _ i _ hs]

theorem positiveDomain_Y {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ)
    (hp : positiveDomain G data θ) : positiveDomain G data (Y G θ i t) := by
  intro s j
  rw [logArg_Y G θ (data s) i j t (hp s i)]
  split_ifs
  · exact mul_pos (Real.exp_pos t) (hp s j)
  · exact hp s j

theorem positiveDomain_Y_iff {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ) :
    positiveDomain G data (Y G θ i t) ↔ positiveDomain G data θ := by
  constructor
  · intro hp
    simpa only [Y_inverse] using positiveDomain_Y G data (Y G θ i t) i (-t) hp
  · exact positiveDomain_Y G data θ i t

theorem positiveDomain_Z_iff {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ) :
    positiveDomain G data (Z G θ i t) ↔ positiveDomain G data θ :=
  positiveDomain_Zscale_iff G data θ i (Real.exp_ne_zero t)

theorem outputsWith_X {m n N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ) :
    outputsWith ρ G data (X θ i t) = outputsWith ρ G data θ := by
  funext s j
  exact evalWith_X ρ G θ (data s) i t j

theorem outputs_Y {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ)
    (hi : i ∉ G.exposed) (hp : positiveDomain G data θ) :
    outputs G data (Y G θ i t) = outputs G data θ := by
  funext s j
  have hji : (j : Fin m) ≠ i := by
    intro he
    exact hi (he ▸ j.property)
  exact (eval_Y G θ (data s) i t (hp s i) j).trans (by simp [hji, outputs, outputsWith])

theorem outputsWith_Zscale {m n N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) {s : ℝ}
    (hs : s ≠ 0) (hi : i ∉ G.exposed) :
    outputsWith ρ G data (Zscale G θ i s) = outputsWith ρ G data θ := by
  funext r j
  have hji : (j : Fin m) ≠ i := by
    intro he
    exact hi (he ▸ j.property)
  exact (evalWith_Zscale ρ G θ (data r) i hs j).trans (by simp [hji, outputsWith])

theorem outputsWith_Z {m n N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ)
    (hi : i ∉ G.exposed) : outputsWith ρ G data (Z G θ i t) = outputsWith ρ G data θ :=
  outputsWith_Zscale ρ G data θ i (Real.exp_ne_zero t) hi

end EML
