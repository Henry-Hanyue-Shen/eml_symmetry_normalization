import EML.Parameters
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section

namespace EML.Experiment

def loss (y : ℝ) : ℝ := (y ^ 2 - 1) ^ 2 + y / 10
def rawLoss (a q : ℝ) : ℝ := loss (a * q)
def lower : ℝ := -103715923169 / 1030792151040
def radius : ℝ := 2073 / 2048
def residual : ℝ := 4 * radius * (radius ^ 2 - 1) - 1 / 10

theorem square_identity (x r g : ℝ) (hg : g = 4 * r * (r ^ 2 - 1) - 1 / 10) :
    loss (-x) - (loss (-r) - g ^ 2 / 4) =
      (x - r + g / 2) ^ 2 + (x - r) ^ 2 * ((x + r) ^ 2 + 2 * r ^ 2 - 3) := by
  rw [hg]
  unfold loss
  ring

theorem negative_axis_lower {x : ℝ} (hx : 0 ≤ x) : lower ≤ loss (-x) := by
  have hr : 0 ≤ radius := by norm_num [radius]
  have hc : 0 ≤ (x + radius) ^ 2 + 2 * radius ^ 2 - 3 := by
    have hm := mul_nonneg hx hr
    have hs := sq_nonneg x
    norm_num [radius] at *
    nlinarith
  have hp := mul_nonneg (sq_nonneg (x - radius)) hc
  have hs := sq_nonneg (x - radius + residual / 2)
  have hi := square_identity x radius residual rfl
  have hlow : lower ≤ loss (-radius) - residual ^ 2 / 4 := by
    norm_num [lower, loss, radius, residual]
  linarith

/-- A single exact lower bound for the quartic on the whole real line. -/
theorem global_lower (y : ℝ) : lower ≤ loss y := by
  by_cases hy : 0 ≤ y
  · have hsq := sq_nonneg (y ^ 2 - 1)
    have hl : lower ≤ 0 := by norm_num [lower]
    unfold loss
    linarith
  · have h := negative_axis_lower (x := -y) (by linarith)
    simpa using h

theorem exact_output_image :
    {y : ℝ | ∃ a ∈ Set.Icc (-1 : ℝ) 1, ∃ q ∈ Set.Icc (1 : ℝ) 2, a*q=y} =
      Set.Icc (-2 : ℝ) 2 := by
  ext y
  constructor
  · rintro ⟨a, ⟨ha0, ha1⟩, q, ⟨hq0, hq1⟩, rfl⟩
    constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ a+1) (by linarith : 0 ≤ q),
      mul_nonneg (by linarith : 0 ≤ 1-a) (by linarith : 0 ≤ q)]
  · rintro ⟨hy0, hy1⟩
    refine ⟨y/2, ⟨by linarith, by linarith⟩, 2, ⟨by norm_num, le_rfl⟩, ?_⟩
    ring

theorem raw_objective_nonconvex_midpoint :
    rawLoss (-1/10) 1 + rawLoss (1/10) 1 < 2 * rawLoss 0 1 := by
  norm_num [rawLoss, loss]

theorem displayed_candidate_bound :
    (-2073/4096 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 ∧
    lower ≤ rawLoss (-2073/4096) 2 ∧
    rawLoss (-2073/4096) 2 = -8850396451483/87960930222080 ∧
    rawLoss (-2073/4096) 2 - lower ≤ 1/1000000 ∧
    ∀ a q : ℝ, rawLoss (-2073/4096) 2 ≤ rawLoss a q + 1/1000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · exact global_lower _
  · norm_num [rawLoss, loss]
  · norm_num [rawLoss, loss, lower]
  · intro a q
    have h := global_lower (a*q)
    have hw : rawLoss (-2073/4096) 2 - lower ≤ 1/1000000 := by
      norm_num [rawLoss, loss, lower]
    change lower ≤ rawLoss a q at h
    linarith

end EML.Experiment
