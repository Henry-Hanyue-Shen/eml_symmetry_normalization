import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace EML

abbrev Params (m : ℕ) := Fin m → Fin 6 → ℝ

abbrev a : Fin 6 := 0
abbrev b : Fin 6 := 1
abbrev c : Fin 6 := 2
abbrev d : Fin 6 := 3
abbrev e : Fin 6 := 4
abbrev f : Fin 6 := 5

/-- Fixed untied DAG: an operand is input data or a strictly earlier gate. -/
structure Graph (m n : ℕ) where
  left : Fin m → Sum (Fin n) (Fin m)
  right : Fin m → Sum (Fin n) (Fin m)
  left_before : ∀ i j, left i = Sum.inr j → j.val < i.val
  right_before : ∀ i j, right i = Sum.inr j → j.val < i.val
  exposed : Finset (Fin m)

def active {m : ℕ} (θ : Params m) (i : Fin m) : Prop := θ i a ≠ 0 ∨ θ i d ≠ 0

noncomputable def hiddenActive {m n : ℕ} (G : Graph m n) (θ : Params m) : Finset (Fin m) := by
  classical
  exact G.exposedᶜ.filter (fun i => θ i a ≠ 0 ∨ θ i d ≠ 0)

end EML
