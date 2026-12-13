import EML.NormalizationTheorem
import EML.ActionSmoothness
import EML.SliceSmooth
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxHeartbeats 300000

namespace EML
variable {m n N : ℕ}

theorem clearC_contDiff (i : Fin m) : ContDiff ℝ ⊤ (fun θ : Params m => clearC θ i) := by
  have h : ContDiff ℝ ⊤ (fun θ : Params m => (θ, -θ i c)) :=
    contDiff_id.prod (contDiff_apply_apply ℝ ℝ i c).neg
  have hh := (contDiff_X (m := m) (k := ⊤) i).comp h
  exact hh

theorem unitLog_contDiffAt (G : Graph m n) (θ : Params m) (i : Fin m)
    (hl : θ i e ≠ 0 ∨ θ i f ≠ 0) :
    ContDiffAt ℝ ⊤ (fun η => unitLog G η i) θ := by
  have hp := pair_sq_pos hl
  have hs : ContDiffAt ℝ ⊤ (fun η : Params m => Real.sqrt ((η i e)^2+(η i f)^2)) θ :=
    (((contDiff_apply_apply ℝ ℝ i e).pow 2).add
      ((contDiff_apply_apply ℝ ℝ i f).pow 2)).contDiffAt.sqrt hp.ne'
  have hi := hs.inv (Real.sqrt_pos.mpr hp).ne'
  have ht : ContDiffAt ℝ ⊤ (fun η : Params m =>
      (η, Real.log ((Real.sqrt ((η i e)^2+(η i f)^2))⁻¹))) θ :=
    contDiffAt_id.prod (hi.log (inv_ne_zero (Real.sqrt_pos.mpr hp).ne'))
  have hy := (contDiff_Y (k := ⊤) G i).contDiffAt.comp θ ht
  exact hy

theorem unitAmp_contDiffAt (G : Graph m n) (θ : Params m) (i : Fin m)
    (ha : active θ i) : ContDiffAt ℝ ⊤ (fun η => unitAmp G η i) θ := by
  have hp := pair_sq_pos ha
  have hs : ContDiffAt ℝ ⊤ (fun η : Params m => (Real.sqrt ((η i a)^2+(η i d)^2))⁻¹) θ :=
    ((((contDiff_apply_apply ℝ ℝ i a).pow 2).add
      ((contDiff_apply_apply ℝ ℝ i d).pow 2)).contDiffAt.sqrt hp.ne').inv
        (Real.sqrt_pos.mpr hp).ne'
  apply contDiffAt_pi.mpr
  intro j
  apply contDiffAt_pi.mpr
  intro q
  dsimp only [unitAmp, Zscale]
  split_ifs
  · exact hs.mul (contDiff_apply_apply ℝ ℝ j q).contDiffAt
  · exact (contDiff_apply_apply ℝ ℝ j q).contDiffAt
  · exact (contDiff_apply_apply ℝ ℝ j b).contDiffAt.div hs (inv_sqrt_pair_pos ha).ne'
  · exact (contDiff_apply_apply ℝ ℝ j b).contDiffAt
  · exact (contDiff_apply_apply ℝ ℝ j e).contDiffAt.div hs (inv_sqrt_pair_pos ha).ne'
  · exact (contDiff_apply_apply ℝ ℝ j e).contDiffAt
  · exact (contDiff_apply_apply ℝ ℝ j q).contDiffAt

theorem normalizeAt_contDiffAt (G : Graph m n) (θ : Params m) (i : Fin m)
    (hl : logPairs θ) (ha : fullyActive G θ) :
    ContDiffAt ℝ ⊤ (fun η => normalizeAt G η i) θ := by
  classical
  by_cases hi : i ∈ G.exposed
  · simpa only [normalizeAt, if_pos hi] using (clearC_contDiff i).contDiffAt (x := θ)
  · have hlx : clearC θ i i e ≠ 0 ∨ clearC θ i i f ≠ 0 := by simpa [clearC] using hl i
    have hax : active (unitLog G (clearC θ i) i) i := by
      simpa [unitLog] using clearC_active θ i (ha i hi)
    have hc : ContDiffAt ℝ ⊤ (fun η : Params m => clearC η i) θ := (clearC_contDiff i).contDiffAt
    have hy := (unitLog_contDiffAt G _ i hlx).comp θ hc
    have h := (unitAmp_contDiffAt G _ i hax).comp θ hy
    simpa only [normalizeAt, if_neg hi] using h

theorem normalizePrefix_contDiffAt (G : Graph m n) (θ : Params m)
    (hl : logPairs θ) (ha : fullyActive G θ) (k : ℕ) :
    ContDiffAt ℝ ⊤ (fun η => normalizePrefix G η k) θ := by
  induction k with
  | zero => exact contDiffAt_id
  | succ k ih =>
    by_cases hk : k < m
    · have hh := normalizePrefix_invariants G θ hl ha k
      simpa only [normalizePrefix, dif_pos hk] using
        (normalizeAt_contDiffAt G _ ⟨k,hk⟩ hh.1 hh.2).comp θ ih
    · simpa only [normalizePrefix, dif_neg hk] using ih

theorem normalize_contDiffOn [NeZero N] (G : Graph m n) (data : Fin N → Fin n → ℝ) :
    ContDiffOn ℝ ⊤ (normalize G) {θ | positiveDomain G data θ ∧ fullyActive G θ} := by
  intro θ hθ
  exact (normalizePrefix_contDiffAt G θ (logPair_ne_zero G data hθ.1) hθ.2 m).contDiffWithinAt

theorem normalizeAt_fixed (G : Graph m n) (θ : Params m) (hn : normalized G θ) (i : Fin m) :
    normalizeAt G θ i = θ := by
  classical
  have hc : clearC θ i = θ := by simp [clearC, (hn i).1]
  by_cases hi : i ∈ G.exposed
  · simp [normalizeAt, hi, hc]
  · have hl : unitLog G θ i = θ := by simp [unitLog, ((hn i).2 hi).1]
    have ha : unitAmp G θ i = θ := by simp [unitAmp, ((hn i).2 hi).2]
    simp [normalizeAt, hi, hc, hl, ha]

theorem normalize_fixed (G : Graph m n) (θ : Params m) (hn : normalized G θ) :
    normalize G θ = θ := by
  have h : ∀ k, normalizePrefix G θ k = θ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [normalizePrefix, ih]
      split_ifs
      · exact normalizeAt_fixed G θ hn _
      · rfl
  exact h m

theorem normalized_fullyActive (G : Graph m n) (θ : Params m) (hn : normalized G θ) :
    fullyActive G θ := by
  intro i hi
  by_contra h
  have hz : θ i a = 0 ∧ θ i d = 0 := by simpa [active] using h
  have hh := ((hn i).2 hi).2
  simp [hz.1,hz.2] at hh

theorem normalize_idempotent [NeZero N] (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (θ : Params m) (hp : positiveDomain G data θ) (ha : fullyActive G θ) :
    normalize G (normalize G θ) = normalize G θ :=
  normalize_fixed G _ (normalization_theorem G data θ hp ha).2.2

theorem normalize_image [NeZero N] (G : Graph m n) (data : Fin N → Fin n → ℝ) :
    normalize G '' {θ | positiveDomain G data θ ∧ fullyActive G θ} =
      {θ | positiveDomain G data θ ∧ normalized G θ} := by
  ext θ
  constructor
  · rintro ⟨η,hη,rfl⟩
    have hh := normalization_theorem G data η hη.1 hη.2
    exact ⟨hh.1,hh.2.2⟩
  · intro hθ
    exact ⟨θ,⟨hθ.1,normalized_fullyActive G θ hθ.2⟩,normalize_fixed G θ hθ.2⟩

end EML
