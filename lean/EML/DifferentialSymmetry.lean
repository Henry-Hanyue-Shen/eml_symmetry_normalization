import EML.Actions
import EML.Generators
import EML.DomainInvariance
import EML.Smoothness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace EML

theorem hasDerivAt_X {m : ℕ} (θ : Params m) (i : Fin m) :
    HasDerivAt (X θ i) (Xgen θ i) 0 := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  apply hasDerivAt_pi.2
  intro j
  apply hasDerivAt_pi.2
  intro k
  by_cases hj : j = i
  · subst j
    fin_cases k
    · simpa [X, Xgen, a, b, c, d, e, f] using he.mul_const (θ i a)
    · simpa [X, Xgen, a, b, c, d, e, f] using hasDerivAt_const (0 : ℝ) (θ i b)
    · simpa [X, Xgen, a, b, c, d, e, f] using (hasDerivAt_id (0 : ℝ)).const_add (θ i c)
    · simpa [X, Xgen, a, b, c, d, e, f] using hasDerivAt_const (0 : ℝ) (θ i d)
    · simpa [X, Xgen, a, b, c, d, e, f] using hasDerivAt_const (0 : ℝ) (θ i e)
    · simpa [X, Xgen, a, b, c, d, e, f] using hasDerivAt_const (0 : ℝ) (θ i f)
  · simpa [X, Xgen, hj] using hasDerivAt_const (0 : ℝ) (θ j k)

theorem hasDerivAt_Y {m n : ℕ} (G : Graph m n) (θ : Params m) (i : Fin m) :
    HasDerivAt (Y G θ i) (Ygen G θ i) 0 := by
  apply hasDerivAt_pi.2
  intro j
  apply hasDerivAt_pi.2
  intro k
  fin_cases k
  · simpa [Y, Ygen, a, b, c, d, e, f] using hasDerivAt_const (0 : ℝ) (θ j a)
  · simpa [Y, Ygen, a, b, c, d, e, f] using hasDerivAt_const (0 : ℝ) (θ j b)
  · by_cases hl : G.left j = Sum.inr i
    · simpa [Y, Ygen, hl, a, b, c, d, e, f, mul_comm, mul_left_comm] using
        (hasDerivAt_const (0 : ℝ) (θ j c)).sub
          ((hasDerivAt_id (0 : ℝ)).const_mul (θ j b * θ i d))
    · simpa [Y, Ygen, hl, a, b, c, d, e, f] using hasDerivAt_const (0 : ℝ) (θ j c)
  · simpa [Y, Ygen, a, b, c, d, e, f] using hasDerivAt_const (0 : ℝ) (θ j d)
  · by_cases hj : j = i
    · subst j
      simpa [Y, Ygen, a, b, c, d, e, f] using
        (Real.hasDerivAt_exp 0).mul_const (θ i e)
    · simpa [Y, Ygen, hj, a, b, c, d, e, f] using hasDerivAt_const (0 : ℝ) (θ j e)
  · by_cases hj : j = i
    · subst j
      simpa [Y, Ygen, G.right_not_self, a, b, c, d, e, f] using
        (Real.hasDerivAt_exp 0).mul_const (θ i f)
    · by_cases hr : G.right j = Sum.inr i
      · simpa [Y, Ygen, hj, hr, a, b, c, d, e, f, mul_comm, mul_left_comm] using
          (hasDerivAt_const (0 : ℝ) (θ j f)).sub
            ((hasDerivAt_id (0 : ℝ)).const_mul (θ j e * θ i d))
      · simpa [Y, Ygen, hj, hr, a, b, c, d, e, f] using
          hasDerivAt_const (0 : ℝ) (θ j f)

theorem hasDerivAt_Z {m n : ℕ} (G : Graph m n) (θ : Params m) (i : Fin m) :
    HasDerivAt (Z G θ i) (Zgen G θ i) 0 := by
  apply hasDerivAt_pi.2
  intro j
  apply hasDerivAt_pi.2
  intro k
  fin_cases k
  · by_cases hj : j = i
    · subst j
      simpa [Z, Zscale, Zgen, a, b, c, d, e, f] using
        (Real.hasDerivAt_exp 0).mul_const (θ i a)
    · simpa [Z, Zscale, Zgen, hj, a, b, c, d, e, f] using
        hasDerivAt_const (0 : ℝ) (θ j a)
  · by_cases hl : G.left j = Sum.inr i
    · simpa [Z, Zscale, Zgen, hl, a, b, c, d, e, f] using
        (hasDerivAt_const (0 : ℝ) (θ j b)).div (Real.hasDerivAt_exp 0) (by simp)
    · simpa [Z, Zscale, Zgen, hl, a, b, c, d, e, f] using
        hasDerivAt_const (0 : ℝ) (θ j b)
  · simpa [Z, Zscale, Zgen, a, b, c, d, e, f] using
      hasDerivAt_const (0 : ℝ) (θ j c)
  · by_cases hj : j = i
    · subst j
      simpa [Z, Zscale, Zgen, a, b, c, d, e, f] using
        (Real.hasDerivAt_exp 0).mul_const (θ i d)
    · simpa [Z, Zscale, Zgen, hj, a, b, c, d, e, f] using
        hasDerivAt_const (0 : ℝ) (θ j d)
  · by_cases hr : G.right j = Sum.inr i
    · simpa [Z, Zscale, Zgen, hr, a, b, c, d, e, f] using
        (hasDerivAt_const (0 : ℝ) (θ j e)).div (Real.hasDerivAt_exp 0) (by simp)
    · simpa [Z, Zscale, Zgen, hr, a, b, c, d, e, f] using
        hasDerivAt_const (0 : ℝ) (θ j e)
  · simpa [Z, Zscale, Zgen, a, b, c, d, e, f] using
      hasDerivAt_const (0 : ℝ) (θ j f)

theorem fderiv_annihilate_of_curve_invariant
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : E → F) (curve : ℝ → E) (θ V : E)
    (hQ : DifferentiableAt ℝ Q θ) (hcurve : HasDerivAt curve V 0)
    (hzero : curve 0 = θ) (hinv : ∀ t, Q (curve t) = Q θ) :
    fderiv ℝ Q θ V = 0 := by
  have hc := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve hzero.symm
  have he : Q ∘ curve = fun _ => Q θ := funext hinv
  rw [he] at hc
  exact hc.unique (hasDerivAt_const (0 : ℝ) (Q θ))

noncomputable def outputLoss {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ) : Params m → ℝ :=
  fun θ => Φ (outputs G data θ)

theorem outputLoss_differentiableAt {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (hp : positiveDomain G data θ)
    (hΦ : DifferentiableAt ℝ Φ (outputs G data θ)) :
    DifferentiableAt ℝ (outputLoss G data Φ) θ :=
  hΦ.comp θ ((outputs_contDiffAt (k := 1) G data θ hp).differentiableAt (by norm_num))

theorem outputLoss_fderiv_X {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m)
    (hQ : DifferentiableAt ℝ (outputLoss G data Φ) θ) :
    fderiv ℝ (outputLoss G data Φ) θ (Xgen θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _ hQ (hasDerivAt_X θ i) (X_zero θ i)
    (fun t => congrArg Φ (outputsWith_X Real.log G data θ i t))

theorem outputLoss_fderiv_Y {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hi : i ∉ G.exposed) (hp : positiveDomain G data θ)
    (hQ : DifferentiableAt ℝ (outputLoss G data Φ) θ) :
    fderiv ℝ (outputLoss G data Φ) θ (Ygen G θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _ hQ (hasDerivAt_Y G θ i) (Y_zero G θ i)
    (fun t => congrArg Φ (outputs_Y G data θ i t hi hp))

theorem outputLoss_fderiv_Z {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : DifferentiableAt ℝ (outputLoss G data Φ) θ) :
    fderiv ℝ (outputLoss G data Φ) θ (Zgen G θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _ hQ (hasDerivAt_Z G θ i) (Z_zero G θ i)
    (fun t => congrArg Φ (outputsWith_Z Real.log G data θ i t hi))

theorem outputs_fderiv_generator {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (hp : positiveDomain G data θ)
    (s : GenIndex G θ) : fderiv ℝ (outputs G data) θ (generator G θ s) = 0 := by
  have hd := (outputs_contDiffAt (k := 1) G data θ hp).differentiableAt (by norm_num)
  rcases s with i | (i | i)
  · exact fderiv_annihilate_of_curve_invariant _ _ θ _ hd (hasDerivAt_X θ i)
      (X_zero θ i) (outputsWith_X Real.log G data θ i)
  · exact fderiv_annihilate_of_curve_invariant _ _ θ _ hd (hasDerivAt_Y G θ i)
      (Y_zero G θ i) (fun t => outputs_Y G data θ i t i.property hp)
  · exact fderiv_annihilate_of_curve_invariant _ _ θ _ hd (hasDerivAt_Z G θ i)
      (Z_zero G θ i) (fun t => outputsWith_Z Real.log G data θ i t
        ((mem_hiddenActive G θ i).1 i.property).1)

end EML
