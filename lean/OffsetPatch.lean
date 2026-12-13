import OffsetCompatibility
import RegionalFixture

namespace KAEML.OffsetStructure
open EML Regional.Fixture

/-- Uniform strict minor gap on the previously bounded two-dimensional patch. -/
theorem patch_minor_bound (u v : ℝ) (h : rect u v) :
    ζ u v 2 e*ζ u v 1 f-ζ u v 1 e*ζ u v 2 f ≤ -(2869:ℝ)/10000 := by
  change (1+u/100)*((3:ℝ)/10+u/100)-(1+v/100)*((3:ℝ)/5+v/100) ≤ _
  rcases h with ⟨hu0,hu1,hv0,hv1⟩
  have hA : (1+u/100)*((3:ℝ)/10+u/100) ≤ (101:ℝ)/100*(31/100) := by
    apply mul_le_mul <;> nlinarith
  have hB : (3:ℝ)/5 ≤ (1+v/100)*((3:ℝ)/5+v/100) := by
    nlinarith [sq_nonneg v]
  linarith

/-- Excludes every regular all-zero-offset raw array, with no magnitude or c box. -/
theorem regular_zero_patch_excluded (θ : Params 3) (hl : logPairs θ)
    (ha : fullyActive G θ) (hz : ZeroOffsets θ) : normalize G θ ∉ Regional.Fixture.Z := by
  rintro ⟨u,v,h,he⟩
  have hm := (normalized_compatible G θ hl ha hz).2.2 1 2 0 (by rfl) (by rfl)
  rw [he] at hm
  have hb := patch_minor_bound u v h
  linarith

end KAEML.OffsetStructure
