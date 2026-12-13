import EML.DifferentialSymmetry
import EML.ActionSmoothness
import EML.Rank

namespace EML

noncomputable def parameterHessian {m : ℕ} (Q : Params m → ℝ) (θ : Params m) :=
  fderiv ℝ (fderiv ℝ Q) θ

theorem stationary_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E → ℝ) (U : Set E) (hU : IsOpen U) (θ z : E) (B : E → E)
    (hz : z ∈ U) (hB : DifferentiableAt ℝ B z) (hBz : B z = θ)
    (hinv : ∀ x ∈ U, Q (B x) = Q x)
    (hQ : DifferentiableAt ℝ Q θ) (hstationary : fderiv ℝ Q θ = 0) :
    fderiv ℝ Q z = 0 := by
  have hq : HasFDerivAt Q (0 : E →L[ℝ] ℝ) θ := by simpa [hstationary] using hQ.hasFDerivAt
  rw [← hBz] at hq
  have hcomp := hq.comp z (hB.hasFDerivAt)
  have he : Q =ᶠ[nhds z] Q ∘ B := by
    filter_upwards [hU.mem_nhds hz] with x hx
    exact (hinv x hx).symm
  have hh : HasFDerivAt Q (0 : E →L[ℝ] ℝ) z := by
    simpa using hcomp.congr_of_eventuallyEq he
  exact hh.fderiv

theorem hessian_annihilate_stationary_curve {m : ℕ} (Q : Params m → ℝ)
    (θ V : Params m) (curve : ℝ → Params m) (hq : ContDiffAt ℝ 2 Q θ)
    (hc : HasDerivAt curve V 0) (hzero : curve 0 = θ)
    (hstat : ∀ t, fderiv ℝ Q (curve t) = 0) : parameterHessian Q θ V = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ Q) θ :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply fderiv_annihilate_of_curve_invariant _ curve θ V hd hc hzero
  intro t
  rw [hstat t, ← hzero, hstat 0]

theorem outputLoss_hessian_X {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hp : positiveDomain G data θ)
    (hq : ContDiffAt ℝ 2 (outputLoss G data Φ) θ)
    (hstat : fderiv ℝ (outputLoss G data Φ) θ = 0) :
    parameterHessian (outputLoss G data Φ) θ (Xgen θ i) = 0 := by
  apply hessian_annihilate_stationary_curve _ θ _ (X θ i) hq (hasDerivAt_X θ i) (X_zero θ i)
  intro t
  apply stationary_transport _ {p | positiveDomain G data p} (positiveDomain_isOpen G data)
    θ (X θ i t) (fun p => X p i (-t))
  · exact (positiveDomain_X_iff G data θ i t).2 hp
  · exact ((contDiff_X_fixed (k := 1) i (-t)).differentiable (by norm_num)).differentiableAt
  · exact X_inverse θ i t
  · intro x hx
    exact congrArg Φ (outputsWith_X Real.log G data x i (-t))
  · exact hq.differentiableAt (by norm_num)
  · exact hstat

theorem outputLoss_hessian_Y {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hi : i ∉ G.exposed) (hp : positiveDomain G data θ)
    (hq : ContDiffAt ℝ 2 (outputLoss G data Φ) θ)
    (hstat : fderiv ℝ (outputLoss G data Φ) θ = 0) :
    parameterHessian (outputLoss G data Φ) θ (Ygen G θ i) = 0 := by
  apply hessian_annihilate_stationary_curve _ θ _ (Y G θ i) hq (hasDerivAt_Y G θ i) (Y_zero G θ i)
  intro t
  apply stationary_transport _ {p | positiveDomain G data p} (positiveDomain_isOpen G data)
    θ (Y G θ i t) (fun p => Y G p i (-t))
  · exact positiveDomain_Y G data θ i t hp
  · exact ((contDiff_Y_fixed (k := 1) G i (-t)).differentiable (by norm_num)).differentiableAt
  · exact Y_inverse G θ i t
  · intro x hx
    exact congrArg Φ (outputs_Y G data x i (-t) hi hx)
  · exact hq.differentiableAt (by norm_num)
  · exact hstat

theorem outputLoss_hessian_Z {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hi : i ∉ G.exposed) (hp : positiveDomain G data θ)
    (hq : ContDiffAt ℝ 2 (outputLoss G data Φ) θ)
    (hstat : fderiv ℝ (outputLoss G data Φ) θ = 0) :
    parameterHessian (outputLoss G data Φ) θ (Zgen G θ i) = 0 := by
  apply hessian_annihilate_stationary_curve _ θ _ (Z G θ i) hq (hasDerivAt_Z G θ i) (Z_zero G θ i)
  intro t
  apply stationary_transport _ {p | positiveDomain G data p} (positiveDomain_isOpen G data)
    θ (Z G θ i t) (fun p => Z G p i (-t))
  · exact (positiveDomain_Z_iff G data θ i t).2 hp
  · exact ((contDiff_Z_fixed (k := 1) G i (-t)).differentiable (by norm_num)).differentiableAt
  · exact Z_inverse G θ i t
  · intro x hx
    exact congrArg Φ (outputsWith_Z Real.log G data x i (-t) hi)
  · exact hq.differentiableAt (by norm_num)
  · exact hstat

theorem outputLoss_hessian_generator {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (hp : positiveDomain G data θ)
    (hq : ContDiffAt ℝ 2 (outputLoss G data Φ) θ)
    (hstat : fderiv ℝ (outputLoss G data Φ) θ = 0) (s : GenIndex G θ) :
    parameterHessian (outputLoss G data Φ) θ (generator G θ s) = 0 := by
  rcases s with i | (i | i)
  · exact outputLoss_hessian_X G data Φ θ i hp hq hstat
  · exact outputLoss_hessian_Y G data Φ θ i i.property hp hq hstat
  · exact outputLoss_hessian_Z G data Φ θ i
      ((mem_hiddenActive G θ i).1 i.property).1 hp hq hstat

theorem outputLoss_hessian_nullity {m n N : ℕ} [NeZero N] (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (hp : positiveDomain G data θ)
    (hq : ContDiffAt ℝ 2 (outputLoss G data Φ) θ)
    (hstat : fderiv ℝ (outputLoss G data Φ) θ = 0) :
    2*m - G.exposed.card + (hiddenActive G θ).card ≤
      Module.finrank ℝ (LinearMap.ker (parameterHessian (outputLoss G data Φ) θ).toLinearMap) :=
  generator_kernel_finrank_lower G θ (logPair_ne_zero G data hp)
    (parameterHessian (outputLoss G data Φ) θ).toLinearMap
    (outputLoss_hessian_generator G data Φ θ hp hq hstat)

noncomputable def fixedMultiplierObjective {m n N r : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (lam0 : ℝ) (lam : Fin r → ℝ)
    (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (Ψ : Fin r → (Fin N → G.exposed → ℝ) → ℝ) : Params m → ℝ :=
  outputLoss G data (fun y => lam0 * Φ y + ∑ j, lam j * Ψ j y)

theorem fixedMultiplierObjective_contDiffAt {m n N r : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (lam0 : ℝ) (lam : Fin r → ℝ)
    (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (Ψ : Fin r → (Fin N → G.exposed → ℝ) → ℝ) (θ : Params m)
    (hp : positiveDomain G data θ) (hΦ : ContDiffAt ℝ 2 Φ (outputs G data θ))
    (hΨ : ∀ j, ContDiffAt ℝ 2 (Ψ j) (outputs G data θ)) :
    ContDiffAt ℝ 2 (fixedMultiplierObjective G data lam0 lam Φ Ψ) θ := by
  have hs : ContDiffAt ℝ 2 (fun y => ∑ j, lam j * Ψ j y) (outputs G data θ) :=
    ContDiffAt.sum (fun j hj => contDiffAt_const.mul (hΨ j))
  exact ((contDiffAt_const.mul hΦ).add hs).comp θ (outputs_contDiffAt G data θ hp)

theorem fixedMultiplier_parameterHessian_nullity {m n N r : ℕ} [NeZero N]
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (lam0 : ℝ) (lam : Fin r → ℝ)
    (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (Ψ : Fin r → (Fin N → G.exposed → ℝ) → ℝ) (θ : Params m)
    (hp : positiveDomain G data θ) (hΦ : ContDiffAt ℝ 2 Φ (outputs G data θ))
    (hΨ : ∀ j, ContDiffAt ℝ 2 (Ψ j) (outputs G data θ))
    (hstat : fderiv ℝ (fixedMultiplierObjective G data lam0 lam Φ Ψ) θ = 0) :
    2*m - G.exposed.card + (hiddenActive G θ).card ≤
      Module.finrank ℝ (LinearMap.ker
        (parameterHessian (fixedMultiplierObjective G data lam0 lam Φ Ψ) θ).toLinearMap) :=
  outputLoss_hessian_nullity G data _ θ hp
    (fixedMultiplierObjective_contDiffAt G data lam0 lam Φ Ψ θ hp hΦ hΨ) hstat

end EML
