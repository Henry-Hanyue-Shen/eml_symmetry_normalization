import EML.ExperimentBounds
import EML.Evaluation
import Mathlib.Tactic.FinCases

noncomputable section
namespace EML.Experiment

def oneGate : Graph 1 1 where
  left _ := .inl 0
  right _ := .inl 0
  left_before := by intros; contradiction
  right_before := by intros; contradiction
  exposed := Finset.univ

def chart (amplitude q : ℝ) : Params 1 :=
  fun _ j => if j = EML.a then amplitude else if j = EML.c then Real.log q
    else if j = EML.f then 1 else 0

theorem chart_positiveDomain (amplitude q : ℝ) (data : Fin 1 → Fin 1 → ℝ) :
    positiveDomain oneGate data (chart amplitude q) := by
  intro s i
  change 0 < (0:ℝ) * data s 0 + 1
  norm_num

theorem chart_output (amplitude q : ℝ) (hq : 0 < q) (x : Fin 1 → ℝ) :
    eval oneGate (chart amplitude q) x 0 = amplitude*q := by
  change evalWith Real.log oneGate (chart amplitude q) x 0 = amplitude*q
  rw [evalWith_eq]
  simp [chart, oneGate, a, b, c, d, e, f, Real.exp_log hq]

theorem chart_objective (amplitude q : ℝ) (hq : 0 < q) (x : Fin 1 → ℝ) :
    loss (eval oneGate (chart amplitude q) x 0) = rawLoss amplitude q := by
  rw [chart_output amplitude q hq x]
  rfl

/-- Each of the nine exact bound endpoints guarantees the one-gate
EML objective under c=log(q), with q in the stated positive interval. -/
theorem IsBound.actual_eml_regret {amplitude q L U ε : ℝ}
    (h : IsBound amplitude q L U ε) (x : Fin 1 → ℝ) :
    ∀ z r : ℝ, 1 ≤ r → r ≤ 2 →
      loss (eval oneGate (chart amplitude q) x 0) ≤
        loss (eval oneGate (chart z r) x 0) + ε := by
  intro z r hr _
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one h.2.1.1
  rw [chart_objective amplitude q hq x,
    chart_objective z r (lt_of_lt_of_le zero_lt_one hr) x]
  exact h.global_regret z r

end EML.Experiment
