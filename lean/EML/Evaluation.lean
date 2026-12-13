import EML.Parameters
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace EML

noncomputable def evalWith {m n : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  let u := match h : G.left i with
    | .inl k => x k
    | .inr j => evalWith ρ G θ x j
  let v := match h : G.right i with
    | .inl k => x k
    | .inr j => evalWith ρ G θ x j
  θ i a * Real.exp (θ i b * u + θ i c) + θ i d * ρ (θ i e * v + θ i f)
termination_by i.val
decreasing_by
  · exact G.left_before _ _ h
  · exact G.right_before _ _ h

noncomputable def operandWith {m n : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) : Sum (Fin n) (Fin m) → ℝ
  | .inl k => x k
  | .inr j => evalWith ρ G θ x j

noncomputable def logArgWith {m n : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  θ i e * operandWith ρ G θ x (G.right i) + θ i f

noncomputable abbrev eval {m n : ℕ} := @evalWith m n Real.log
noncomputable abbrev operand {m n : ℕ} := @operandWith m n Real.log
noncomputable abbrev logArg {m n : ℕ} := @logArgWith m n Real.log

theorem evalWith_eq {m n : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (θ : Params m) (x : Fin n → ℝ) (i : Fin m) :
    evalWith ρ G θ x i =
      θ i a * Real.exp (θ i b * operandWith ρ G θ x (G.left i) + θ i c) +
      θ i d * ρ (logArgWith ρ G θ x i) := by
  rw [evalWith]
  simp only [operandWith, logArgWith]
  cases G.left i <;> cases G.right i <;> rfl

def positiveDomain {m n N : ℕ} (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (θ : Params m) : Prop := ∀ s i, 0 < logArg G θ (data s) i

noncomputable def outputsWith {m n N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) : Fin N → G.exposed → ℝ :=
  fun s i => evalWith ρ G θ (data s) i

noncomputable abbrev outputs {m n N : ℕ} := @outputsWith m n N Real.log

theorem Graph.left_ne_self {m n : ℕ} (G : Graph m n) (i : Fin m) :
    G.left i ≠ Sum.inr i := by
  intro h
  exact (lt_irrefl _) (G.left_before i i h)

theorem Graph.right_ne_self {m n : ℕ} (G : Graph m n) (i : Fin m) :
    G.right i ≠ Sum.inr i := by
  intro h
  exact (lt_irrefl _) (G.right_before i i h)

theorem logPair_ne_zero {m n N : ℕ} [NeZero N] (G : Graph m n)
    (data : Fin N → Fin n → ℝ) {θ : Params m} (hθ : positiveDomain G data θ)
    (i : Fin m) : θ i e ≠ 0 ∨ θ i f ≠ 0 := by
  by_contra h
  push_neg at h
  have hp := hθ 0 i
  simp [logArgWith, h.1, h.2] at hp

end EML
