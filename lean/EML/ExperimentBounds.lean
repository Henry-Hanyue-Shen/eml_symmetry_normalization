import EML.QuarticBound

namespace EML.Experiment

def IsBound (a q L U ε : ℝ) : Prop :=
  a ∈ Set.Icc (-1 : ℝ) 1 ∧ q ∈ Set.Icc (1 : ℝ) 2 ∧
  (∀ x z : ℝ, L ≤ rawLoss x z) ∧ rawLoss a q = U ∧ U-L ≤ ε

theorem IsBound.global_regret {a q L U ε : ℝ} (h : IsBound a q L U ε) :
    ∀ x z : ℝ, rawLoss a q ≤ rawLoss x z + ε := by
  intro x z
  rcases h with ⟨_, _, hl, hu, hw⟩
  have hb := hl x z
  linarith

/-- Exact mathematical guarantee for the saved normalized_1d_bernstein_100 witness. -/
theorem normalized_1d_bernstein_100 :
    IsBound (-1/2 : ℝ) (2 : ℝ) (-17/160 : ℝ) (-1/10 : ℝ) (1/100 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · intro x z
    have h := global_lower (x*z)
    have hl : (-17/160 : ℝ) ≤ lower := by norm_num [lower]
    exact hl.trans h
  · norm_num [rawLoss, loss]
  · norm_num

/-- Exact mathematical guarantee for the saved normalized_1d_bernstein_10000 witness. -/
theorem normalized_1d_bernstein_10000 :
    IsBound (-259/512 : ℝ) (2 : ℝ) (-101304689/1006632960 : ℝ) (-2160714347/21474836480 : ℝ) (1/10000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · intro x z
    have h := global_lower (x*z)
    have hl : (-101304689/1006632960 : ℝ) ≤ lower := by norm_num [lower]
    exact hl.trans h
  · norm_num [rawLoss, loss]
  · norm_num

/-- Exact mathematical guarantee for the saved normalized_1d_bernstein_1000000 witness. -/
theorem normalized_1d_bernstein_1000000 :
    IsBound (-2073/4096 : ℝ) (2 : ℝ) (-103715923169/1030792151040 : ℝ) (-8850396451483/87960930222080 : ℝ) (1/1000000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · intro x z
    have h := global_lower (x*z)
    have hl : (-103715923169/1030792151040 : ℝ) ≤ lower := by norm_num [lower]
    exact hl.trans h
  · norm_num [rawLoss, loss]
  · norm_num

/-- Exact mathematical guarantee for the saved scalar_derivative_roots_100 witness. -/
theorem scalar_derivative_roots_100 :
    IsBound (-21/40 : ℝ) (2 : ℝ) (-41/400 : ℝ) (-15119/160000 : ℝ) (1/100 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · intro x z
    have h := global_lower (x*z)
    have hl : (-41/400 : ℝ) ≤ lower := by norm_num [lower]
    exact hl.trans h
  · norm_num [rawLoss, loss]
  · norm_num

/-- Exact mathematical guarantee for the saved scalar_derivative_roots_10000 witness. -/
theorem scalar_derivative_roots_10000 :
    IsBound (-81/160 : ℝ) (2 : ℝ) (-51519/512000 : ℝ) (-4121279/40960000 : ℝ) (1/10000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · intro x z
    have h := global_lower (x*z)
    have hl : (-51519/512000 : ℝ) ≤ lower := by norm_num [lower]
    exact hl.trans h
  · norm_num [rawLoss, loss]
  · norm_num

/-- Exact mathematical guarantee for the saved scalar_derivative_roots_1000000 witness. -/
theorem scalar_derivative_roots_1000000 :
    IsBound (-81/160 : ℝ) (2 : ℝ) (-32970473/327680000 : ℝ) (-4121279/40960000 : ℝ) (1/1000000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · intro x z
    have h := global_lower (x*z)
    have hl : (-32970473/327680000 : ℝ) ≤ lower := by norm_num [lower]
    exact hl.trans h
  · norm_num [rawLoss, loss]
  · norm_num

/-- Exact mathematical guarantee for the saved original_2d_bernstein_100 witness. -/
theorem original_2d_bernstein_100 :
    IsBound (-17/32 : ℝ) (61/32 : ℝ) (-3619/32768 : ℝ) (-553145811499/5497558138880 : ℝ) (1/100 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · intro x z
    have h := global_lower (x*z)
    have hl : (-3619/32768 : ℝ) ≤ lower := by norm_num [lower]
    exact hl.trans h
  · norm_num [rawLoss, loss]
  · norm_num

/-- Exact mathematical guarantee for the saved original_2d_bernstein_10000 witness. -/
theorem original_2d_bernstein_10000 :
    IsBound (-107/128 : ℝ) (155/128 : ℝ) (-221476094031/2199023255552 : ℝ) (-7250246071286623/72057594037927936 : ℝ) (1/10000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · intro x z
    have h := global_lower (x*z)
    have hl : (-221476094031/2199023255552 : ℝ) ≤ lower := by norm_num [lower]
    exact hl.trans h
  · norm_num [rawLoss, loss]
  · norm_num

/-- Exact mathematical guarantee for the saved original_2d_bernstein_1000000 witness. -/
theorem original_2d_bernstein_1000000 :
    IsBound (-919/1024 : ℝ) (1155/1024 : ℝ) (-15205019111757203195769/151115727451828646838272 : ℝ) (-121638944519319246502031/1208925819614629174706176 : ℝ) (1/1000000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · intro x z
    have h := global_lower (x*z)
    have hl : (-15205019111757203195769/151115727451828646838272 : ℝ) ≤ lower := by norm_num [lower]
    exact hl.trans h
  · norm_num [rawLoss, loss]
  · norm_num

end EML.Experiment
