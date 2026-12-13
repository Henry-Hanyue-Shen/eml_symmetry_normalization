import EML.DifferentialSymmetry
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace EML

theorem sum_six (v : Fin 6 → ℝ) :
    (∑ k, v k) = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change v 0 + (v 1 + (v 2 + (v 3 + (v 4 + (v 5 + 0))))) = _
  ring

def coordinateUnit {m : ℕ} (i : Fin m) (k : Fin 6) : Params m :=
  fun j q => if j = i then (if q = k then 1 else 0) else 0

noncomputable def coordinateGradient {m : ℕ} (Q : Params m → ℝ)
    (θ : Params m) : Params m :=
  fun i k => fderiv ℝ Q θ (coordinateUnit i k)

def pairing {m : ℕ} (g v : Params m) : ℝ := ∑ i, ∑ k, g i k * v i k

theorem coordinate_expansion {m : ℕ} (v : Params m) :
    v = ∑ i, ∑ k, v i k • coordinateUnit i k := by
  classical
  ext j q
  simp [coordinateUnit, Finset.sum_apply, Pi.smul_apply]

theorem fderiv_eq_pairing {m : ℕ} (Q : Params m → ℝ) (θ v : Params m) :
    fderiv ℝ Q θ v = pairing (coordinateGradient Q θ) v := by
  conv_lhs => rw [coordinate_expansion v]
  simp [pairing, coordinateGradient, map_sum, mul_comm]

theorem pairing_Xgen {m : ℕ} (g θ : Params m) (i : Fin m) :
    pairing g (Xgen θ i) = g i c - θ i a * g i a := by
  classical
  simp [pairing, Xgen, sum_six, a, b, c, d, e, f]
  ring

def leftParents {m n : ℕ} (G : Graph m n) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => G.left j = Sum.inr i)

def rightParents {m n : ℕ} (G : Graph m n) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => G.right j = Sum.inr i)

theorem pairing_Zgen {m n : ℕ} (G : Graph m n) (g θ : Params m) (i : Fin m) :
    pairing g (Zgen G θ i) = θ i a * g i a + θ i d * g i d -
      (∑ j ∈ leftParents G i, θ j b * g j b) -
      (∑ j ∈ rightParents G i, θ j e * g j e) := by
  classical
  simp only [pairing, Zgen, mul_add, Finset.sum_add_distrib]
  have hself : (∑ j, ∑ q, g j q *
      (if j = i then (if q = a then θ i a else if q = d then θ i d else 0) else 0)) =
      θ i a * g i a + θ i d * g i d := by
    simp [sum_six, a, b, c, d, e, f]
    ring
  rw [hself]
  have hl : (∑ j, ∑ q, g j q * (if G.left j = Sum.inr i ∧ q = b then -θ j b else 0)) =
      -(∑ j ∈ leftParents G i, θ j b * g j b) := by
    simp [leftParents, sum_six, a, b, c, d, e, f,
      Finset.sum_filter, Finset.sum_neg_distrib, mul_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp
  have hr : (∑ j, ∑ q, g j q * (if G.right j = Sum.inr i ∧ q = e then -θ j e else 0)) =
      -(∑ j ∈ rightParents G i, θ j e * g j e) := by
    simp [rightParents, sum_six, a, b, c, d, e, f,
      Finset.sum_filter, Finset.sum_neg_distrib, mul_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp
  rw [hl, hr]
  ring

def plainStep {m : ℕ} (θ g : Params m) (η : ℝ) : Params m :=
  fun i k => θ i k - η * g i k

noncomputable def invariantI {m : ℕ} (θ : Params m) (i : Fin m) : ℝ :=
  θ i c - θ i a ^ 2 / 2

noncomputable def invariantJ {m n : ℕ} (G : Graph m n) (θ : Params m) (i : Fin m) : ℝ :=
  (θ i a ^ 2 + θ i d ^ 2 - (∑ j ∈ leftParents G i, θ j b ^ 2) -
    (∑ j ∈ rightParents G i, θ j e ^ 2)) / 2

theorem plainStep_I {m : ℕ} (θ g : Params m) (η : ℝ) (i : Fin m)
    (h : pairing g (Xgen θ i) = 0) :
    invariantI (plainStep θ g η) i - invariantI θ i = -(η ^ 2 / 2) * g i a ^ 2 := by
  rw [pairing_Xgen] at h
  dsimp [invariantI, plainStep]
  have hg : g i c = θ i a * g i a := sub_eq_zero.mp h
  rw [hg]
  ring

theorem sum_step_squares {m : ℕ} (S : Finset (Fin m)) (θ g : Params m)
    (η : ℝ) (q : Fin 6) :
    (∑ j ∈ S, (plainStep θ g η j q) ^ 2) =
      (∑ j ∈ S, θ j q ^ 2) - 2 * η * (∑ j ∈ S, θ j q * g j q) +
      η ^ 2 * (∑ j ∈ S, g j q ^ 2) := by
  simp only [plainStep, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem plainStep_J {m n : ℕ} (G : Graph m n) (θ g : Params m)
    (η : ℝ) (i : Fin m) (h : pairing g (Zgen G θ i) = 0) :
    invariantJ G (plainStep θ g η) i - invariantJ G θ i =
      η ^ 2 / 2 * (g i a ^ 2 + g i d ^ 2 -
        (∑ j ∈ leftParents G i, g j b ^ 2) -
        (∑ j ∈ rightParents G i, g j e ^ 2)) := by
  rw [pairing_Zgen] at h
  simp only [invariantJ]
  rw [sum_step_squares, sum_step_squares]
  simp only [plainStep]
  linear_combination -η * h

theorem outputLoss_plainStep_I {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (η : ℝ) (i : Fin m)
    (hQ : DifferentiableAt ℝ (outputLoss G data Φ) θ) :
    invariantI (plainStep θ (coordinateGradient (outputLoss G data Φ) θ) η) i -
      invariantI θ i = -(η ^ 2 / 2) * coordinateGradient (outputLoss G data Φ) θ i a ^ 2 := by
  apply plainStep_I
  rw [← fderiv_eq_pairing]
  exact outputLoss_fderiv_X G data Φ θ i hQ

theorem outputLoss_plainStep_J {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (η : ℝ) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : DifferentiableAt ℝ (outputLoss G data Φ) θ) :
    let g := coordinateGradient (outputLoss G data Φ) θ
    invariantJ G (plainStep θ g η) i - invariantJ G θ i =
      η ^ 2 / 2 * (g i a ^ 2 + g i d ^ 2 -
        (∑ j ∈ leftParents G i, g j b ^ 2) -
        (∑ j ∈ rightParents G i, g j e ^ 2)) := by
  apply plainStep_J
  rw [← fderiv_eq_pairing]
  exact outputLoss_fderiv_Z G data Φ θ i hi hQ

theorem hasDerivAt_invariantI {m : ℕ} (γ : ℝ → Params m) (v : Params m)
    (t : ℝ) (i : Fin m) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => invariantI (γ s) i) (v i c - γ t i a * v i a) t := by
  have hc := hasDerivAt_pi.1 (hasDerivAt_pi.1 hγ i) c
  have ha := hasDerivAt_pi.1 (hasDerivAt_pi.1 hγ i) a
  convert hc.sub ((ha.pow 2).div_const 2) using 1 <;> simp [invariantI] <;> ring

theorem hasDerivAt_invariantJ {m n : ℕ} (G : Graph m n) (γ : ℝ → Params m)
    (v : Params m) (t : ℝ) (i : Fin m) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => invariantJ G (γ s) i)
      (γ t i a * v i a + γ t i d * v i d -
        (∑ j ∈ leftParents G i, γ t j b * v j b) -
        (∑ j ∈ rightParents G i, γ t j e * v j e)) t := by
  have hc (j : Fin m) (q : Fin 6) := hasDerivAt_pi.1 (hasDerivAt_pi.1 hγ j) q
  have hl : HasDerivAt (fun s => ∑ j ∈ leftParents G i, γ s j b ^ 2)
      (∑ j ∈ leftParents G i, 2 * γ t j b * v j b) t := by
    apply HasDerivAt.sum
    intro j hj
    simpa using (hc j b).pow 2
  have hr : HasDerivAt (fun s => ∑ j ∈ rightParents G i, γ s j e ^ 2)
      (∑ j ∈ rightParents G i, 2 * γ t j e * v j e) t := by
    apply HasDerivAt.sum
    intro j hj
    simpa using (hc j e).pow 2
  convert ((((hc i a).pow 2).add ((hc i d).pow 2)).sub hl |>.sub hr).div_const 2 using 1
  simp only [show 2 - 1 = (1 : ℕ) from rfl, pow_one, Nat.cast_ofNat]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

theorem contDiff_invariantI {m : ℕ} {k : WithTop ℕ∞} (i : Fin m) :
    ContDiff ℝ k (fun θ : Params m => invariantI θ i) :=
  (contDiff_apply_apply ℝ ℝ i c).sub ((contDiff_apply_apply ℝ ℝ i a).pow 2 |>.div_const 2)

theorem contDiff_invariantJ {m n : ℕ} {k : WithTop ℕ∞} (G : Graph m n) (i : Fin m) :
    ContDiff ℝ k (fun θ : Params m => invariantJ G θ i) := by
  have hc (j : Fin m) (q : Fin 6) : ContDiff ℝ k (fun θ : Params m => θ j q) :=
    contDiff_apply_apply ℝ ℝ j q
  have hl : ContDiff ℝ k (fun θ : Params m => ∑ j ∈ leftParents G i, θ j b ^ 2) :=
    ContDiff.sum (fun j hj => (hc j b).pow 2)
  have hr : ContDiff ℝ k (fun θ : Params m => ∑ j ∈ rightParents G i, θ j e ^ 2) :=
    ContDiff.sum (fun j hj => (hc j e).pow 2)
  exact ((((hc i a).pow 2).add ((hc i d).pow 2)).sub hl |>.sub hr).div_const 2

theorem hasDerivAt_parameterLine {m : ℕ} (θ v : Params m) :
    HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ

theorem fderiv_invariantI {m : ℕ} (θ v : Params m) (i : Fin m) :
    fderiv ℝ (fun p => invariantI p i) θ v = v i c - θ i a * v i a := by
  have hd : DifferentiableAt ℝ (fun p => invariantI p i) θ :=
    ((contDiff_invariantI (k := 1) i).differentiable (by norm_num)).differentiableAt
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_parameterLine θ v) (by simp)
  have he := hc.unique (hasDerivAt_invariantI _ v 0 i (hasDerivAt_parameterLine θ v))
  simpa using he

theorem fderiv_invariantJ {m n : ℕ} (G : Graph m n) (θ v : Params m) (i : Fin m) :
    fderiv ℝ (fun p => invariantJ G p i) θ v = θ i a * v i a + θ i d * v i d -
      (∑ j ∈ leftParents G i, θ j b * v j b) -
      (∑ j ∈ rightParents G i, θ j e * v j e) := by
  have hd : DifferentiableAt ℝ (fun p => invariantJ G p i) θ :=
    ((contDiff_invariantJ (k := 1) G i).differentiable (by norm_num)).differentiableAt
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_parameterLine θ v) (by simp)
  have he := hc.unique (hasDerivAt_invariantJ G _ v 0 i (hasDerivAt_parameterLine θ v))
  simpa using he

theorem coordinateGradient_invariantI {m : ℕ} (θ : Params m) (i : Fin m) :
    coordinateGradient (fun p => invariantI p i) θ = Xgen θ i := by
  ext j q
  simp only [coordinateGradient, fderiv_invariantI]
  by_cases hj : j = i
  · subst j
    fin_cases q <;> simp (config := { decide := true }) [coordinateUnit, Xgen, a, c]
  · simp [coordinateUnit, Xgen, hj, Ne.symm hj]

theorem coordinateGradient_invariantJ {m n : ℕ} (G : Graph m n) (θ : Params m) (i : Fin m) :
    coordinateGradient (fun p => invariantJ G p i) θ = Zgen G θ i := by
  classical
  ext j q
  simp only [coordinateGradient, fderiv_invariantJ]
  fin_cases q <;>
    simp (config := { decide := true }) [coordinateUnit, Zgen, leftParents, rightParents,
      Finset.sum_filter, a, b, c, d, e, f, eq_comm]
  all_goals split_ifs <;> simp_all

theorem outputLoss_flow_I_deriv {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (γ : ℝ → Params m) (t : ℝ) (i : Fin m)
    (hQ : DifferentiableAt ℝ (outputLoss G data Φ) (γ t))
    (hγ : HasDerivAt γ (-coordinateGradient (outputLoss G data Φ) (γ t)) t) :
    HasDerivAt (fun s => invariantI (γ s) i) 0 t := by
  have hx := outputLoss_fderiv_X G data Φ (γ t) i hQ
  rw [fderiv_eq_pairing, pairing_Xgen] at hx
  convert hasDerivAt_invariantI γ _ t i hγ using 1
  simp only [Pi.neg_apply]
  linarith

theorem outputLoss_flow_J_deriv {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (γ : ℝ → Params m) (t : ℝ) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : DifferentiableAt ℝ (outputLoss G data Φ) (γ t))
    (hγ : HasDerivAt γ (-coordinateGradient (outputLoss G data Φ) (γ t)) t) :
    HasDerivAt (fun s => invariantJ G (γ s) i) 0 t := by
  have hz := outputLoss_fderiv_Z G data Φ (γ t) i hi hQ
  rw [fderiv_eq_pairing, pairing_Zgen] at hz
  convert hasDerivAt_invariantJ G γ _ t i hγ using 1
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  linarith

theorem outputLoss_flow_I_constant {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (γ : ℝ → Params m) (i : Fin m)
    (hQ : ∀ t, DifferentiableAt ℝ (outputLoss G data Φ) (γ t))
    (hγ : ∀ t, HasDerivAt γ (-coordinateGradient (outputLoss G data Φ) (γ t)) t)
    (s t : ℝ) : invariantI (γ s) i = invariantI (γ t) i :=
  is_const_of_deriv_eq_zero
    (fun r => (outputLoss_flow_I_deriv G data Φ γ r i (hQ r) (hγ r)).differentiableAt)
    (fun r => (outputLoss_flow_I_deriv G data Φ γ r i (hQ r) (hγ r)).deriv) s t

theorem outputLoss_flow_J_constant {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (γ : ℝ → Params m) (i : Fin m) (hi : i ∉ G.exposed)
    (hQ : ∀ t, DifferentiableAt ℝ (outputLoss G data Φ) (γ t))
    (hγ : ∀ t, HasDerivAt γ (-coordinateGradient (outputLoss G data Φ) (γ t)) t)
    (s t : ℝ) : invariantJ G (γ s) i = invariantJ G (γ t) i :=
  is_const_of_deriv_eq_zero
    (fun r => (outputLoss_flow_J_deriv G data Φ γ r i hi (hQ r) (hγ r)).differentiableAt)
    (fun r => (outputLoss_flow_J_deriv G data Φ γ r i hi (hQ r) (hγ r)).deriv) s t

theorem derivative_zero_constant_on_interval (q : ℝ → ℝ) (S : Set ℝ)
    (hS : Convex ℝ S) (hq : ∀ r ∈ S, HasDerivAt q 0 r)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : q s = q t := by
  have hb : ∀ r ∈ S, ‖(0 : ℝ)‖ ≤ (0 : ℝ) := by simp
  have he := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hq r hr).hasDerivWithinAt) hb hs ht
  have hz : ‖q t - q s‖ = 0 := le_antisymm (by simpa using he) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem outputLoss_flow_I_constant_on {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (γ : ℝ → Params m) (i : Fin m) (S : Set ℝ) (hS : Convex ℝ S)
    (hQ : ∀ t ∈ S, DifferentiableAt ℝ (outputLoss G data Φ) (γ t))
    (hγ : ∀ t ∈ S, HasDerivAt γ (-coordinateGradient (outputLoss G data Φ) (γ t)) t)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : invariantI (γ s) i = invariantI (γ t) i :=
  derivative_zero_constant_on_interval _ S hS
    (fun r hr => outputLoss_flow_I_deriv G data Φ γ r i (hQ r hr) (hγ r hr)) hs ht

theorem outputLoss_flow_J_constant_on {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (γ : ℝ → Params m) (i : Fin m) (hi : i ∉ G.exposed) (S : Set ℝ) (hS : Convex ℝ S)
    (hQ : ∀ t ∈ S, DifferentiableAt ℝ (outputLoss G data Φ) (γ t))
    (hγ : ∀ t ∈ S, HasDerivAt γ (-coordinateGradient (outputLoss G data Φ) (γ t)) t)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : invariantJ G (γ s) i = invariantJ G (γ t) i :=
  derivative_zero_constant_on_interval _ S hS
    (fun r hr => outputLoss_flow_J_deriv G data Φ γ r i hi (hQ r hr) (hγ r hr)) hs ht

theorem outputLoss_plainStep_I_nonincreasing {m n N : ℕ} (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (Φ : (Fin N → G.exposed → ℝ) → ℝ)
    (θ : Params m) (η : ℝ) (i : Fin m)
    (hQ : DifferentiableAt ℝ (outputLoss G data Φ) θ) :
    invariantI (plainStep θ (coordinateGradient (outputLoss G data Φ) θ) η) i ≤ invariantI θ i := by
  have h := outputLoss_plainStep_I G data Φ θ η i hQ
  have hn : 0 ≤ η ^ 2 / 2 * coordinateGradient (outputLoss G data Φ) θ i a ^ 2 := by positivity
  nlinarith [h]

theorem finite_adaptive_I_drift {m n N : ℕ} (G : Graph m n)
    (data : ℕ → Fin N → Fin n → ℝ)
    (Φ : ℕ → (Fin N → G.exposed → ℝ) → ℝ) (θ : ℕ → Params m) (η : ℕ → ℝ)
    (hQ : ∀ k, DifferentiableAt ℝ (outputLoss G (data k) (Φ k)) (θ k))
    (hstep : ∀ k, θ (k+1) = plainStep (θ k)
      (coordinateGradient (outputLoss G (data k) (Φ k)) (θ k)) (η k))
    (i : Fin m) (K : ℕ) :
    invariantI (θ K) i - invariantI (θ 0) i =
      ∑ k ∈ Finset.range K, -(η k ^ 2 / 2) *
        coordinateGradient (outputLoss G (data k) (Φ k)) (θ k) i a ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hk := outputLoss_plainStep_I G (data K) (Φ K) (θ K) (η K) i (hQ K)
    rw [← hstep K] at hk
    linarith

theorem finite_adaptive_J_drift {m n N : ℕ} (G : Graph m n)
    (data : ℕ → Fin N → Fin n → ℝ)
    (Φ : ℕ → (Fin N → G.exposed → ℝ) → ℝ) (θ : ℕ → Params m) (η : ℕ → ℝ)
    (hQ : ∀ k, DifferentiableAt ℝ (outputLoss G (data k) (Φ k)) (θ k))
    (hstep : ∀ k, θ (k+1) = plainStep (θ k)
      (coordinateGradient (outputLoss G (data k) (Φ k)) (θ k)) (η k))
    (i : Fin m) (hi : i ∉ G.exposed) (K : ℕ) :
    invariantJ G (θ K) i - invariantJ G (θ 0) i =
      ∑ k ∈ Finset.range K, let g := coordinateGradient (outputLoss G (data k) (Φ k)) (θ k)
        η k ^ 2 / 2 * (g i a ^ 2 + g i d ^ 2 -
          (∑ j ∈ leftParents G i, g j b ^ 2) -
          (∑ j ∈ rightParents G i, g j e ^ 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hk := outputLoss_plainStep_J G (data K) (Φ K) (θ K) (η K) i hi (hQ K)
    dsimp only at hk ⊢
    rw [← hstep K] at hk
    linarith

end EML
