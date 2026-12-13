import RegionalCore

namespace KAEML.Regional
open EML
variable {m n : ℕ}

theorem uniform_log_band (L U p q v t : ℝ) (hL : 0 < L) (hU : 0 < U)
    (hp : 0 < p) (hv : p ≤ |v| ∧ |v| ≤ q)
    (hb : L ≤ |Real.exp t*v| ∧ |Real.exp t*v| ≤ U) :
    Real.log (L/q) ≤ t ∧ t ≤ Real.log (U/p) := by
  have hq : 0 < q := lt_of_lt_of_le hp (hv.1.trans hv.2)
  have he := Real.exp_pos t
  rw [abs_mul,abs_of_pos he] at hb
  have hlow : L ≤ Real.exp t*q := hb.1.trans (mul_le_mul_of_nonneg_left hv.2 he.le)
  have hupp : Real.exp t*p ≤ U :=
    (mul_le_mul_of_nonneg_left hv.1 he.le).trans hb.2
  constructor
  · exact (Real.log_le_iff_le_exp (div_pos hL hq)).mpr ((div_le_iff₀ hq).mpr hlow)
  · exact (Real.le_log_iff_exp_le (div_pos hU hp)).mpr ((le_div_iff₀ hp).mpr hupp)

noncomputable def logRadius (L U p q : ℝ) : ℝ :=
  max |Real.log (L/q)| |Real.log (U/p)|

theorem abs_of_log_band {L U p q t : ℝ}
    (ht : Real.log (L/q) ≤ t ∧ t ≤ Real.log (U/p)) : |t| ≤ logRadius L U p q := by
  apply abs_le.mpr
  constructor
  · have := neg_abs_le (Real.log (L/q))
    have := le_max_left |Real.log (L/q)| |Real.log (U/p)|
    unfold logRadius; linarith
  · have := le_abs_self (Real.log (U/p))
    exact ht.2.trans (this.trans (le_max_right _ _))

theorem uniform_exponent_bounds (G : Graph m n) (L U P Q ζ : Params m)
    (g : Symmetry m) (hp : ∀ i k, k ∈ multiplicative → 0 < P i k)
    (hL : ∀ i k, k ∈ multiplicative → 0 < L i k)
    (hU : ∀ i k, k ∈ multiplicative → 0 < U i k)
    (hζ : ∀ i k, k ∈ multiplicative → P i k ≤ |ζ i k| ∧ |ζ i k| ≤ Q i k)
    (hb : RawBox L U (act G g ζ)) :
    ∀ i k, k ∈ multiplicative →
      |exponent G g i k| ≤ logRadius (L i k) (U i k) (P i k) (Q i k) := by
  intro i k hk
  apply abs_of_log_band
  have hh := (hb i).1 k hk
  rw [act_multiplicative G ζ g i k hk] at hh
  exact uniform_log_band _ _ _ _ _ _ (hL i k hk) (hU i k hk) (hp i k hk) (hζ i k hk) hh

theorem all_symmetry_bounds (G : Graph m n) (g : Symmetry m) (D A E : Fin m → ℝ)
    (hD : ∀ i, |exponent G g i d| ≤ D i)
    (hA : ∀ i, |exponent G g i a| ≤ A i)
    (hE : ∀ i, |exponent G g i e| ≤ E i) :
    (∀ i, |g i 2| ≤ D i) ∧
    (∀ i, |g i 0| ≤ D i+A i) ∧
    (∀ i, |g i 1| ≤ E i+pick (G.right i) D) := by
  have hd : ∀ i, |g i 2| ≤ D i := by intro i; simpa [exponent,a,b,d,e] using hD i
  have ha : ∀ i, |g i 2-g i 0| ≤ A i := by intro i; simpa [exponent,a] using hA i
  have he : ∀ i, |g i 1-pick (G.right i) (fun j => g j 2)| ≤ E i := by
    intro i; simpa [exponent,a,b,d,e] using hE i
  refine ⟨hd,?_,?_⟩
  · intro i
    calc |g i 0| = |g i 2-(g i 2-g i 0)| := by congr 1; ring
         _ ≤ |g i 2|+|g i 2-g i 0| := abs_sub _ _
         _ ≤ D i+A i := add_le_add (hd i) (ha i)
  · intro i
    have hz : |pick (G.right i) (fun j => g j 2)| ≤ pick (G.right i) D := by
      cases h : G.right i <;> simp [pick,h,hd]
    calc |g i 1| = |(g i 1-pick (G.right i) (fun j => g j 2))+
                       pick (G.right i) (fun j => g j 2)| := by congr 1; ring
         _ ≤ |g i 1-pick (G.right i) (fun j => g j 2)|+
                       |pick (G.right i) (fun j => g j 2)| := abs_add _ _
         _ ≤ E i+pick (G.right i) D := add_le_add (he i) hz

end KAEML.Regional
