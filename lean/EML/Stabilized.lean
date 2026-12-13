import EML.Actions
import EML.Evaluation
import EML.DifferentialSymmetry
import EML.StabilizedRank
import EML.Hessian
import EML.Dynamics
import EML.HeterogeneousEvaluation
import EML.AlternativeRegularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

namespace EML

noncomputable def softplus (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

noncomputable def stabilizedLog (δ x : ℝ) : ℝ := Real.log (softplus x + δ)

theorem softplus_pos (x : ℝ) : 0 < softplus x := by
  apply Real.log_pos
  linarith [Real.exp_pos x]

theorem contDiff_softplus {k : WithTop ℕ∞} : ContDiff ℝ k softplus := by
  exact (contDiff_const.add contDiff_id.exp).log (fun x => by
    positivity : ∀ x : ℝ, 1 + Real.exp x ≠ 0)

theorem contDiff_stabilizedLog {k : WithTop ℕ∞} (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ k (stabilizedLog δ) := by
  exact (contDiff_softplus.add contDiff_const).log (fun x =>
    ne_of_gt (add_pos (softplus_pos x) hδ))

theorem stabilized_outputs_contDiffAt {m n N : ℕ} {k : WithTop ℕ∞}
    (δ : ℝ) (hδ : 0 < δ) (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m) :
    ContDiffAt ℝ k (outputsWith (stabilizedLog δ) G data) θ := by
  apply contDiffAt_pi.2
  intro s
  apply contDiffAt_pi.2
  intro i
  exact evalWith_contDiffAt _ G θ (data s)
    (fun _ => (contDiff_stabilizedLog δ hδ).contDiffAt) i

theorem stabilized_outputs_X {m n N : ℕ} (δ : ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ) :
    outputsWith (stabilizedLog δ) G data (X θ i t) =
      outputsWith (stabilizedLog δ) G data θ :=
  outputsWith_X _ G data θ i t

theorem stabilized_outputs_Z {m n N : ℕ} (δ : ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) (t : ℝ)
    (hi : i ∉ G.exposed) :
    outputsWith (stabilizedLog δ) G data (Z G θ i t) =
      outputsWith (stabilizedLog δ) G data θ :=
  outputsWith_Z _ G data θ i t hi

theorem stabilized_outputs_fderiv_X {m n N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m) :
    fderiv ℝ (outputsWith (stabilizedLog δ) G data) θ (Xgen θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _
    ((stabilized_outputs_contDiffAt (k := 1) δ hδ G data θ).differentiableAt (by norm_num))
    (hasDerivAt_X θ i) (X_zero θ i) (stabilized_outputs_X δ G data θ i)

theorem stabilized_outputs_fderiv_Z {m n N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m) (i : Fin m)
    (hi : i ∉ G.exposed) :
    fderiv ℝ (outputsWith (stabilizedLog δ) G data) θ (Zgen G θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _
    ((stabilized_outputs_contDiffAt (k := 1) δ hδ G data θ).differentiableAt (by norm_num))
    (hasDerivAt_Z G θ i) (Z_zero G θ i) (fun t => stabilized_outputs_Z δ G data θ i t hi)

theorem stabilized_outputs_fderiv_XZ {m n N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m) (s : XZIndex G θ) :
    fderiv ℝ (outputsWith (stabilizedLog δ) G data) θ (XZgenerator G θ s) = 0 := by
  rcases s with i | i
  · exact stabilized_outputs_fderiv_X δ hδ G data θ i
  · exact stabilized_outputs_fderiv_Z δ hδ G data θ i
      ((mem_hiddenActive G θ i).1 i.property).1

theorem stabilized_outputs_rank {m n N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (outputsWith (stabilizedLog δ) G data) θ).toLinearMap) ≤
        5*m - (hiddenActive G θ).card :=
  XZ_range_finrank_upper G θ _ (stabilized_outputs_fderiv_XZ δ hδ G data θ)

theorem stabilized_outputs_fullActive_rank {m n N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (G : Graph m n) (data : Fin N → Fin n → ℝ) (θ : Params m)
    (ha : ∀ i, i ∉ G.exposed → active θ i) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (outputsWith (stabilizedLog δ) G data) θ).toLinearMap) ≤
        4*m + G.exposed.card :=
  XZ_fullActive_rank G θ ha _ (stabilized_outputs_fderiv_XZ δ hδ G data θ)

noncomputable def outputLossWith {m n N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ) : Params m → ℝ :=
  fun θ => Φ (outputsWith ρ G data θ)

theorem outputLossWith_fderiv_X {m n N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hQ : DifferentiableAt ℝ (outputLossWith ρ G data Φ) θ) :
    fderiv ℝ (outputLossWith ρ G data Φ) θ (Xgen θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _ hQ (hasDerivAt_X θ i) (X_zero θ i)
    (fun t => congrArg Φ (outputsWith_X ρ G data θ i t))

theorem outputLossWith_fderiv_Z {m n N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : DifferentiableAt ℝ (outputLossWith ρ G data Φ) θ) :
    fderiv ℝ (outputLossWith ρ G data Φ) θ (Zgen G θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _ hQ (hasDerivAt_Z G θ i) (Z_zero G θ i)
    (fun t => congrArg Φ (outputsWith_Z ρ G data θ i t hi))

theorem outputLossWith_hessian_X {m n N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hq : ContDiffAt ℝ 2 (outputLossWith ρ G data Φ) θ)
    (hstat : fderiv ℝ (outputLossWith ρ G data Φ) θ = 0) :
    parameterHessian (outputLossWith ρ G data Φ) θ (Xgen θ i) = 0 := by
  apply hessian_annihilate_stationary_curve _ θ _ (X θ i) hq (hasDerivAt_X θ i) (X_zero θ i)
  intro t
  apply stationary_transport _ Set.univ isOpen_univ θ (X θ i t) (fun p => X p i (-t))
  · trivial
  · exact ((contDiff_X_fixed (k := 1) i (-t)).differentiable (by norm_num)).differentiableAt
  · exact X_inverse θ i t
  · intro x hx
    exact congrArg Φ (outputsWith_X ρ G data x i (-t))
  · exact hq.differentiableAt (by norm_num)
  · exact hstat

theorem outputLossWith_hessian_Z {m n N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hi : i ∉ G.exposed)
    (hq : ContDiffAt ℝ 2 (outputLossWith ρ G data Φ) θ)
    (hstat : fderiv ℝ (outputLossWith ρ G data Φ) θ = 0) :
    parameterHessian (outputLossWith ρ G data Φ) θ (Zgen G θ i) = 0 := by
  apply hessian_annihilate_stationary_curve _ θ _ (Z G θ i) hq (hasDerivAt_Z G θ i) (Z_zero G θ i)
  intro t
  apply stationary_transport _ Set.univ isOpen_univ θ (Z G θ i t) (fun p => Z G p i (-t))
  · trivial
  · exact ((contDiff_Z_fixed (k := 1) G i (-t)).differentiable (by norm_num)).differentiableAt
  · exact Z_inverse G θ i t
  · intro x hx
    exact congrArg Φ (outputsWith_Z ρ G data x i (-t) hi)
  · exact hq.differentiableAt (by norm_num)
  · exact hstat

theorem outputLossWith_hessian_nullity {m n N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (hq : ContDiffAt ℝ 2 (outputLossWith ρ G data Φ) θ)
    (hstat : fderiv ℝ (outputLossWith ρ G data Φ) θ = 0) :
    m + (hiddenActive G θ).card ≤ Module.finrank ℝ
      (LinearMap.ker (parameterHessian (outputLossWith ρ G data Φ) θ).toLinearMap) := by
  apply XZ_kernel_finrank_lower
  intro s
  rcases s with i | i
  · exact outputLossWith_hessian_X ρ G data Φ θ i hq hstat
  · exact outputLossWith_hessian_Z ρ G data Φ θ i
      ((mem_hiddenActive G θ i).1 i.property).1 hq hstat

theorem outputsFamily_fderiv_XZ {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m)
    (hρ : ∀ s j, ContDiffAt ℝ 1 (ρ j) (logArgFamilyWith ρ G θ (data s) j))
    (s : XZIndex G θ) :
    fderiv ℝ (outputsFamilyWith ρ G data) θ (XZgenerator G θ s) = 0 := by
  have hd := (outputsFamilyWith_contDiffAt ρ G data θ hρ).differentiableAt (by norm_num)
  rcases s with i | i
  · exact fderiv_annihilate_of_curve_invariant _ _ θ _ hd
      (hasDerivAt_X θ i) (X_zero θ i) (outputsFamilyWith_X ρ G data θ i)
  · exact fderiv_annihilate_of_curve_invariant _ _ θ _ hd
      (hasDerivAt_Z G θ i) (Z_zero G θ i) (fun t => outputsFamilyWith_Z ρ G data θ i t
        ((mem_hiddenActive G θ i).1 i.property).1)

theorem outputsFamily_rank {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m)
    (hρ : ∀ s j, ContDiffAt ℝ 1 (ρ j) (logArgFamilyWith ρ G θ (data s) j)) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (outputsFamilyWith ρ G data) θ).toLinearMap) ≤
      5*m - (hiddenActive G θ).card :=
  XZ_range_finrank_upper G θ _ (outputsFamily_fderiv_XZ ρ G data θ hρ)

theorem outputsFamily_fullActive_rank {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m)
    (hρ : ∀ s j, ContDiffAt ℝ 1 (ρ j) (logArgFamilyWith ρ G θ (data s) j))
    (ha : ∀ i, i ∉ G.exposed → active θ i) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (outputsFamilyWith ρ G data) θ).toLinearMap) ≤
      4*m + G.exposed.card :=
  XZ_fullActive_rank G θ ha _ (outputsFamily_fderiv_XZ ρ G data θ hρ)

noncomputable def outputLossFamily {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ) : Params m → ℝ :=
  fun θ => Φ (outputsFamilyWith ρ G data θ)

theorem outputLossFamily_contDiffAt {m n N : ℕ} {k : WithTop ℕ∞}
    (ρ : Fin m → ℝ → ℝ) (G : Graph m n) (data : Fin N → Fin n → ℝ)
    (Φ : (Fin N → G.exposed → ℝ) → ℝ) (θ : Params m)
    (hρ : ∀ s j, ContDiffAt ℝ k (ρ j) (logArgFamilyWith ρ G θ (data s) j))
    (hΦ : ContDiffAt ℝ k Φ (outputsFamilyWith ρ G data θ)) :
    ContDiffAt ℝ k (outputLossFamily ρ G data Φ) θ :=
  hΦ.comp θ (outputsFamilyWith_contDiffAt ρ G data θ hρ)

theorem outputLossFamily_fderiv_X {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hQ : DifferentiableAt ℝ (outputLossFamily ρ G data Φ) θ) :
    fderiv ℝ (outputLossFamily ρ G data Φ) θ (Xgen θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _ hQ (hasDerivAt_X θ i) (X_zero θ i)
    (fun t => congrArg Φ (outputsFamilyWith_X ρ G data θ i t))

theorem outputLossFamily_fderiv_Z {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : DifferentiableAt ℝ (outputLossFamily ρ G data Φ) θ) :
    fderiv ℝ (outputLossFamily ρ G data Φ) θ (Zgen G θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _ hQ (hasDerivAt_Z G θ i) (Z_zero G θ i)
    (fun t => congrArg Φ (outputsFamilyWith_Z ρ G data θ i t hi))

theorem outputLossFamily_hessian_XZ {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (hq : ContDiffAt ℝ 2 (outputLossFamily ρ G data Φ) θ)
    (hstat : fderiv ℝ (outputLossFamily ρ G data Φ) θ = 0) (s : XZIndex G θ) :
    parameterHessian (outputLossFamily ρ G data Φ) θ (XZgenerator G θ s) = 0 := by
  rcases s with i | i
  · apply hessian_annihilate_stationary_curve _ θ _ (X θ i) hq (hasDerivAt_X θ i) (X_zero θ i)
    intro t
    apply stationary_transport _ Set.univ isOpen_univ θ (X θ i t) (fun p => X p i (-t))
    · trivial
    · exact ((contDiff_X_fixed (k := 1) i (-t)).differentiable (by norm_num)).differentiableAt
    · exact X_inverse θ i t
    · intro x hx
      exact congrArg Φ (outputsFamilyWith_X ρ G data x i (-t))
    · exact hq.differentiableAt (by norm_num)
    · exact hstat
  · apply hessian_annihilate_stationary_curve _ θ _ (Z G θ i) hq (hasDerivAt_Z G θ i) (Z_zero G θ i)
    intro t
    apply stationary_transport _ Set.univ isOpen_univ θ (Z G θ i t) (fun p => Z G p i (-t))
    · trivial
    · exact ((contDiff_Z_fixed (k := 1) G i (-t)).differentiable (by norm_num)).differentiableAt
    · exact Z_inverse G θ i t
    · intro x hx
      exact congrArg Φ (outputsFamilyWith_Z ρ G data x i (-t)
        ((mem_hiddenActive G θ i).1 i.property).1)
    · exact hq.differentiableAt (by norm_num)
    · exact hstat

theorem outputLossFamily_hessian_nullity {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (hq : ContDiffAt ℝ 2 (outputLossFamily ρ G data Φ) θ)
    (hstat : fderiv ℝ (outputLossFamily ρ G data Φ) θ = 0) :
    m + (hiddenActive G θ).card ≤ Module.finrank ℝ
      (LinearMap.ker (parameterHessian (outputLossFamily ρ G data Φ) θ).toLinearMap) :=
  XZ_kernel_finrank_lower G θ _ (outputLossFamily_hessian_XZ ρ G data Φ θ hq hstat)

theorem outputLossFamily_plainStep_I {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (η : ℝ) (i : Fin m)
    (hQ : DifferentiableAt ℝ (outputLossFamily ρ G data Φ) θ) :
    let g := coordinateGradient (outputLossFamily ρ G data Φ) θ
    invariantI (plainStep θ g η) i - invariantI θ i = -(η ^ 2 / 2) * g i a ^ 2 := by
  apply plainStep_I
  rw [← fderiv_eq_pairing]
  exact outputLossFamily_fderiv_X ρ G data Φ θ i hQ

theorem outputLossFamily_plainStep_J {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (η : ℝ) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : DifferentiableAt ℝ (outputLossFamily ρ G data Φ) θ) :
    let g := coordinateGradient (outputLossFamily ρ G data Φ) θ
    invariantJ G (plainStep θ g η) i - invariantJ G θ i =
      η ^ 2 / 2 * (g i a ^ 2 + g i d ^ 2 -
        (∑ j ∈ leftParents G i, g j b ^ 2) -
        (∑ j ∈ rightParents G i, g j e ^ 2)) := by
  apply plainStep_J
  rw [← fderiv_eq_pairing]
  exact outputLossFamily_fderiv_Z ρ G data Φ θ i hi hQ

theorem outputLossFamily_flow_I_deriv {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (γ : ℝ → Params m) (t : ℝ) (i : Fin m)
    (hQ : DifferentiableAt ℝ (outputLossFamily ρ G data Φ) (γ t))
    (hγ : HasDerivAt γ (-coordinateGradient (outputLossFamily ρ G data Φ) (γ t)) t) :
    HasDerivAt (fun s => invariantI (γ s) i) 0 t := by
  have hx := outputLossFamily_fderiv_X ρ G data Φ (γ t) i hQ
  rw [fderiv_eq_pairing, pairing_Xgen] at hx
  convert hasDerivAt_invariantI γ _ t i hγ using 1
  simp only [Pi.neg_apply]
  linarith

theorem outputLossFamily_flow_J_deriv {m n N : ℕ} (ρ : Fin m → ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (γ : ℝ → Params m) (t : ℝ) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : DifferentiableAt ℝ (outputLossFamily ρ G data Φ) (γ t))
    (hγ : HasDerivAt γ (-coordinateGradient (outputLossFamily ρ G data Φ) (γ t)) t) :
    HasDerivAt (fun s => invariantJ G (γ s) i) 0 t := by
  have hz := outputLossFamily_fderiv_Z ρ G data Φ (γ t) i hi hQ
  rw [fderiv_eq_pairing, pairing_Zgen] at hz
  convert hasDerivAt_invariantJ G γ _ t i hγ using 1
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  linarith

theorem outputsAbsolute_fderiv_XZ {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (hp : absoluteSampleRegular G data θ)
    (s : XZIndex G θ) : fderiv ℝ (outputsAbsolute G data) θ (XZgenerator G θ s) = 0 := by
  have hd := (outputsAbsolute_contDiffAt (k := 1) G data θ hp).differentiableAt (by norm_num)
  rcases s with i | i
  · exact fderiv_annihilate_of_curve_invariant _ _ θ _ hd
      (hasDerivAt_X θ i) (X_zero θ i) (outputsAbsolute_X G data θ i)
  · exact fderiv_annihilate_of_curve_invariant _ _ θ _ hd
      (hasDerivAt_Z G θ i) (Z_zero G θ i) (fun t => outputsAbsolute_Zscale G data θ i
        (Real.exp_pos t) ((mem_hiddenActive G θ i).1 i.property).1)

theorem outputsAbsolute_rank {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (hp : absoluteSampleRegular G data θ) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (outputsAbsolute G data) θ).toLinearMap) ≤
      5*m - (hiddenActive G θ).card :=
  XZ_range_finrank_upper G θ _ (outputsAbsolute_fderiv_XZ G data θ hp)

noncomputable def outputLossAbsolute {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ) : Params m → ℝ :=
  fun θ => Φ (outputsAbsolute G data θ)

theorem outputLossAbsolute_fderiv_X {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hQ : DifferentiableAt ℝ (outputLossAbsolute G data Φ) θ) :
    fderiv ℝ (outputLossAbsolute G data Φ) θ (Xgen θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _ hQ (hasDerivAt_X θ i) (X_zero θ i)
    (fun t => congrArg Φ (outputsAbsolute_X G data θ i t))

theorem outputLossAbsolute_fderiv_Z {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : DifferentiableAt ℝ (outputLossAbsolute G data Φ) θ) :
    fderiv ℝ (outputLossAbsolute G data Φ) θ (Zgen G θ i) = 0 :=
  fderiv_annihilate_of_curve_invariant _ _ θ _ hQ (hasDerivAt_Z G θ i) (Z_zero G θ i)
    (fun t => congrArg Φ (outputsAbsolute_Zscale G data θ i (Real.exp_pos t) hi))

theorem outputLossAbsolute_hessian_XZ {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (hq : ContDiffAt ℝ 2 (outputLossAbsolute G data Φ) θ)
    (hstat : fderiv ℝ (outputLossAbsolute G data Φ) θ = 0) (s : XZIndex G θ) :
    parameterHessian (outputLossAbsolute G data Φ) θ (XZgenerator G θ s) = 0 := by
  rcases s with i | i
  · apply hessian_annihilate_stationary_curve _ θ _ (X θ i) hq (hasDerivAt_X θ i) (X_zero θ i)
    intro t
    apply stationary_transport _ Set.univ isOpen_univ θ (X θ i t) (fun p => X p i (-t))
    · trivial
    · exact ((contDiff_X_fixed (k := 1) i (-t)).differentiable (by norm_num)).differentiableAt
    · exact X_inverse θ i t
    · intro x hx
      exact congrArg Φ (outputsAbsolute_X G data x i (-t))
    · exact hq.differentiableAt (by norm_num)
    · exact hstat
  · apply hessian_annihilate_stationary_curve _ θ _ (Z G θ i) hq (hasDerivAt_Z G θ i) (Z_zero G θ i)
    intro t
    apply stationary_transport _ Set.univ isOpen_univ θ (Z G θ i t) (fun p => Z G p i (-t))
    · trivial
    · exact ((contDiff_Z_fixed (k := 1) G i (-t)).differentiable (by norm_num)).differentiableAt
    · exact Z_inverse G θ i t
    · intro x hx
      exact congrArg Φ (outputsAbsolute_Zscale G data x i (Real.exp_pos (-t))
        ((mem_hiddenActive G θ i).1 i.property).1)
    · exact hq.differentiableAt (by norm_num)
    · exact hstat

theorem outputLossAbsolute_hessian_nullity {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (hq : ContDiffAt ℝ 2 (outputLossAbsolute G data Φ) θ)
    (hstat : fderiv ℝ (outputLossAbsolute G data Φ) θ = 0) :
    m + (hiddenActive G θ).card ≤ Module.finrank ℝ
      (LinearMap.ker (parameterHessian (outputLossAbsolute G data Φ) θ).toLinearMap) :=
  XZ_kernel_finrank_lower G θ _ (outputLossAbsolute_hessian_XZ G data Φ θ hq hstat)

theorem outputLossAbsolute_plainStep_I {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (η : ℝ) (i : Fin m)
    (hQ : DifferentiableAt ℝ (outputLossAbsolute G data Φ) θ) :
    let g := coordinateGradient (outputLossAbsolute G data Φ) θ
    invariantI (plainStep θ g η) i - invariantI θ i = -(η ^ 2 / 2) * g i a ^ 2 := by
  apply plainStep_I
  rw [← fderiv_eq_pairing]
  exact outputLossAbsolute_fderiv_X G data Φ θ i hQ

theorem outputLossAbsolute_plainStep_J {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (η : ℝ) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : DifferentiableAt ℝ (outputLossAbsolute G data Φ) θ) :
    let g := coordinateGradient (outputLossAbsolute G data Φ) θ
    invariantJ G (plainStep θ g η) i - invariantJ G θ i =
      η ^ 2 / 2 * (g i a ^ 2 + g i d ^ 2 -
        (∑ j ∈ leftParents G i, g j b ^ 2) -
        (∑ j ∈ rightParents G i, g j e ^ 2)) := by
  apply plainStep_J
  rw [← fderiv_eq_pairing]
  exact outputLossAbsolute_fderiv_Z G data Φ θ i hi hQ

theorem outputLossAbsolute_flow_I_deriv {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (γ : ℝ → Params m) (t : ℝ) (i : Fin m)
    (hQ : DifferentiableAt ℝ (outputLossAbsolute G data Φ) (γ t))
    (hγ : HasDerivAt γ (-coordinateGradient (outputLossAbsolute G data Φ) (γ t)) t) :
    HasDerivAt (fun s => invariantI (γ s) i) 0 t := by
  have hx := outputLossAbsolute_fderiv_X G data Φ (γ t) i hQ
  rw [fderiv_eq_pairing, pairing_Xgen] at hx
  convert hasDerivAt_invariantI γ _ t i hγ using 1
  simp only [Pi.neg_apply]
  linarith

theorem outputLossAbsolute_flow_J_deriv {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (γ : ℝ → Params m) (t : ℝ) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : DifferentiableAt ℝ (outputLossAbsolute G data Φ) (γ t))
    (hγ : HasDerivAt γ (-coordinateGradient (outputLossAbsolute G data Φ) (γ t)) t) :
    HasDerivAt (fun s => invariantJ G (γ s) i) 0 t := by
  have hz := outputLossAbsolute_fderiv_Z G data Φ (γ t) i hi hQ
  rw [fderiv_eq_pairing, pairing_Zgen] at hz
  convert hasDerivAt_invariantJ G γ _ t i hγ using 1
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  linarith

theorem lt_softplus (x : ℝ) : x < softplus x := by
  apply (Real.lt_log_iff_exp_lt (by positivity : 0 < 1 + Real.exp x)).2
  linarith

theorem hasDerivAt_softplus (x : ℝ) :
    HasDerivAt softplus (Real.exp x / (1 + Real.exp x)) x := by
  simpa [softplus] using ((Real.hasDerivAt_exp x).const_add 1).log
    (by positivity : 1 + Real.exp x ≠ 0)

theorem hasDerivAt_stabilizedLog (δ x : ℝ) (hδ : 0 < δ) :
    HasDerivAt (stabilizedLog δ)
      ((Real.exp x / (1 + Real.exp x)) / (softplus x + δ)) x := by
  simpa [stabilizedLog] using ((hasDerivAt_softplus x).add_const δ).log
    (ne_of_gt (add_pos (softplus_pos x) hδ))

theorem stabilizedLog_deriv (δ x : ℝ) (hδ : 0 < δ) :
    deriv (stabilizedLog δ) x =
      (Real.exp x / (1 + Real.exp x)) / (softplus x + δ) :=
  (hasDerivAt_stabilizedLog δ x hδ).deriv

theorem sigmoid_lt_one (x : ℝ) : Real.exp x / (1 + Real.exp x) < 1 := by
  apply (div_lt_one (by positivity : 0 < 1 + Real.exp x)).2
  linarith

theorem stabilizedLog_scaled_deriv_lt_one (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    B * deriv (stabilizedLog δ) B < 1 := by
  rw [stabilizedLog_deriv δ B hδ, ← mul_div_assoc]
  apply (div_lt_one (add_pos (softplus_pos B) hδ)).2
  have h := mul_lt_mul_of_pos_left (sigmoid_lt_one B) hB
  have hb := lt_softplus B
  nlinarith

noncomputable def stabilizedYDefect (δ B t : ℝ) : ℝ :=
  stabilizedLog δ (Real.exp t * B) - stabilizedLog δ B - t

theorem hasDerivAt_stabilizedYDefect (δ B : ℝ) (hδ : 0 < δ) :
    HasDerivAt (stabilizedYDefect δ B)
      (B * deriv (stabilizedLog δ) B - 1) 0 := by
  have he : HasDerivAt (fun t : ℝ => Real.exp t * B) B 0 := by
    simpa using (Real.hasDerivAt_exp 0).mul_const B
  have hr := (hasDerivAt_stabilizedLog δ B hδ)
  rw [← stabilizedLog_deriv δ B hδ] at hr
  have hc := hr.comp_of_eq 0 he (by simp)
  convert (hc.sub_const (stabilizedLog δ B)).sub (hasDerivAt_id (0 : ℝ)) using 1 <;>
    simp [stabilizedYDefect, mul_comm]

theorem stabilizedYDefect_deriv_neg (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    deriv (stabilizedYDefect δ B) 0 < 0 := by
  rw [(hasDerivAt_stabilizedYDefect δ B hδ).deriv]
  linarith [stabilizedLog_scaled_deriv_lt_one δ B hδ hB]

noncomputable def stabilizedCounterOutput (δ B t : ℝ) : ℝ :=
  Real.exp (stabilizedLog δ (Real.exp t * B) - t)

theorem hasDerivAt_stabilizedCounterOutput (δ B : ℝ) (hδ : 0 < δ) :
    HasDerivAt (stabilizedCounterOutput δ B)
      (Real.exp (stabilizedLog δ B) * (B * deriv (stabilizedLog δ) B - 1)) 0 := by
  have h := ((hasDerivAt_stabilizedYDefect δ B hδ).add_const
    (stabilizedLog δ B)).exp
  have he : (fun x => Real.exp (stabilizedYDefect δ B x + stabilizedLog δ B)) =
      stabilizedCounterOutput δ B := by
    funext t
    simp only [stabilizedCounterOutput, stabilizedYDefect]
    congr 1
    ring
  rw [he] at h
  simpa [stabilizedYDefect] using h

theorem stabilizedCounterOutput_deriv_neg (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    deriv (stabilizedCounterOutput δ B) 0 < 0 := by
  rw [(hasDerivAt_stabilizedCounterOutput δ B hδ).deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by
    linarith [stabilizedLog_scaled_deriv_lt_one δ B hδ hB])

theorem stabilizedCounterOutput_not_constant (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ¬ (∀ t, stabilizedCounterOutput δ B t = stabilizedCounterOutput δ B 0) := by
  intro h
  have he : stabilizedCounterOutput δ B = fun _ => stabilizedCounterOutput δ B 0 :=
    funext h
  have hd := stabilizedCounterOutput_deriv_neg δ B hδ hB
  rw [he, deriv_const] at hd
  exact lt_irrefl _ hd

theorem abs_positive_scale (s y : ℝ) (hs : 0 < s) : |s * y| = s * |y| := by
  rw [abs_mul, abs_of_pos hs]

theorem absolute_log_parent_compensation (s e y f : ℝ) (hs : 0 < s) :
    Real.log |(e / s) * |s * y| + f| = Real.log |e * |y| + f| := by
  rw [abs_positive_scale s y hs]
  congr 2
  field_simp
  ring

def stabilizedCounterGraph : Graph 2 1 where
  left i := if i = 0 then Sum.inl 0 else Sum.inr 0
  right _ := Sum.inl 0
  left_before := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  right_before := by intro i j h; cases h
  exposed := {1}

noncomputable def stabilizedCounterParams (B : ℝ) : Params 2 :=
  ![![0, 0, 0, 1, 0, B], ![1, 1, 0, 0, 0, 1]]

theorem stabilizedCounter_Y_params (B t : ℝ) :
    Y stabilizedCounterGraph (stabilizedCounterParams B) 0 t =
      ![![0, 0, 0, 1, 0, Real.exp t * B], ![1, 1, -t, 0, 0, 1]] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp (config := { decide := true }) [Y, stabilizedCounterGraph,
      stabilizedCounterParams, a, b, c, d, e, f]
  all_goals rfl

theorem stabilizedCounter_actual_output (δ B t : ℝ) :
    evalWith (stabilizedLog δ) stabilizedCounterGraph
      (Y stabilizedCounterGraph (stabilizedCounterParams B) 0 t) (fun _ => 0) 1 =
      stabilizedCounterOutput δ B t := by
  rw [stabilizedCounter_Y_params, evalWith_eq]
  simp [stabilizedCounterGraph, a, b, c, d, e, f, operandWith, logArgWith]
  rw [evalWith_eq]
  simp [stabilizedCounterGraph, a, b, c, d, e, f, operandWith, logArgWith,
    stabilizedCounterOutput, sub_eq_add_neg]
  rfl

theorem stabilized_actual_Y_not_invariant (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ¬ (∀ t, evalWith (stabilizedLog δ) stabilizedCounterGraph
      (Y stabilizedCounterGraph (stabilizedCounterParams B) 0 t) (fun _ => 0) 1 =
      evalWith (stabilizedLog δ) stabilizedCounterGraph
        (stabilizedCounterParams B) (fun _ => 0) 1) := by
  intro h
  apply stabilizedCounterOutput_not_constant δ B hδ hB
  intro t
  rw [← stabilizedCounter_actual_output δ B t, h t,
    ← stabilizedCounter_actual_output δ B 0, Y_zero]

end EML
