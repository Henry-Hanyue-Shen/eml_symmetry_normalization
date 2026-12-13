import EML.Actions
import EML.Generators
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

namespace EML

variable {m n : ℕ}

theorem X_before (θ : Params m) (i j : Fin m) (t : ℝ) (h : j.val < i.val) :
    X θ i t j = θ j := by
  have hne : j ≠ i := by intro he; subst j; omega
  funext q
  simp [X, hne]

theorem Y_before (G : Graph m n) (θ : Params m) (i j : Fin m) (t : ℝ)
    (h : j.val < i.val) : Y G θ i t j = θ j := by
  have hne : j ≠ i := by intro he; subst j; omega
  have hl : G.left j ≠ Sum.inr i := by intro he; have := G.left_before j i he; omega
  have hr : G.right j ≠ Sum.inr i := by intro he; have := G.right_before j i he; omega
  funext q
  simp only [Y, hne, hl, hr, ite_false, sub_zero]
  split_ifs <;> simp_all

theorem Zscale_before (G : Graph m n) (θ : Params m) (i j : Fin m) (s : ℝ)
    (h : j.val < i.val) : Zscale G θ i s j = θ j := by
  have hne : j ≠ i := by intro he; subst j; omega
  have hl : G.left j ≠ Sum.inr i := by intro he; have := G.left_before j i he; omega
  have hr : G.right j ≠ Sum.inr i := by intro he; have := G.right_before j i he; omega
  funext q
  simp only [Zscale, hne, hl, hr, ite_false, ite_self]
  split_ifs <;> simp_all

theorem pair_sq_pos {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < x^2 + y^2 := by
  rcases h with hx | hy
  · have := sq_pos_of_ne_zero hx
    nlinarith [sq_nonneg y]
  · have := sq_pos_of_ne_zero hy
    nlinarith [sq_nonneg x]

theorem inv_sqrt_pair_pos {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < (Real.sqrt (x^2 + y^2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (pair_sq_pos h))

theorem unit_pair {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    ((Real.sqrt (x^2+y^2))⁻¹*x)^2 + ((Real.sqrt (x^2+y^2))⁻¹*y)^2 = 1 := by
  have hq := pair_sq_pos h
  have hs : Real.sqrt (x^2+y^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hq)
  have he := Real.sq_sqrt hq.le
  field_simp

noncomputable def clearC (θ : Params m) (i : Fin m) : Params m := X θ i (-θ i c)

noncomputable def unitLog (G : Graph m n) (θ : Params m) (i : Fin m) : Params m :=
  Y G θ i (Real.log ((Real.sqrt ((θ i e)^2 + (θ i f)^2))⁻¹))

noncomputable def unitAmp (G : Graph m n) (θ : Params m) (i : Fin m) : Params m :=
  Zscale G θ i ((Real.sqrt ((θ i a)^2 + (θ i d)^2))⁻¹)

def normalizedRow (G : Graph m n) (θ : Params m) (i : Fin m) : Prop :=
  θ i c = 0 ∧ (i ∉ G.exposed → (θ i e)^2 + (θ i f)^2 = 1 ∧
    (θ i a)^2 + (θ i d)^2 = 1)

def normalized (G : Graph m n) (θ : Params m) : Prop := ∀ i, normalizedRow G θ i

noncomputable def normalizeAt (G : Graph m n) (θ : Params m) (i : Fin m) : Params m :=
  let θX := clearC θ i
  if i ∈ G.exposed then θX else unitAmp G (unitLog G θX i) i

@[simp] theorem clearC_c (θ : Params m) (i : Fin m) : clearC θ i i c = 0 := by
  simp [clearC]

@[simp] theorem unitLog_c (G : Graph m n) (θ : Params m) (i : Fin m) :
    unitLog G θ i i c = θ i c := by simp [unitLog, G.left_ne_self]

@[simp] theorem unitLog_a (G : Graph m n) (θ : Params m) (i : Fin m) :
    unitLog G θ i i a = θ i a := by simp [unitLog]

@[simp] theorem unitLog_d (G : Graph m n) (θ : Params m) (i : Fin m) :
    unitLog G θ i i d = θ i d := by simp [unitLog]

@[simp] theorem unitAmp_c (G : Graph m n) (θ : Params m) (i : Fin m) :
    unitAmp G θ i i c = θ i c := by simp [unitAmp]

@[simp] theorem unitAmp_e (G : Graph m n) (θ : Params m) (i : Fin m) :
    unitAmp G θ i i e = θ i e := by simp [unitAmp, G.right_ne_self]

@[simp] theorem unitAmp_f (G : Graph m n) (θ : Params m) (i : Fin m) :
    unitAmp G θ i i f = θ i f := by simp [unitAmp]

theorem unitLog_pair (G : Graph m n) (θ : Params m) (i : Fin m)
    (hlog : θ i e ≠ 0 ∨ θ i f ≠ 0) :
    (unitLog G θ i i e)^2 + (unitLog G θ i i f)^2 = 1 := by
  simp only [unitLog, Y_e, Y_f, ite_true, G.right_ne_self, ite_false, sub_zero]
  rw [Real.exp_log (inv_sqrt_pair_pos hlog)]
  exact unit_pair hlog

theorem unitAmp_pair (G : Graph m n) (θ : Params m) (i : Fin m)
    (hamp : active θ i) :
    (unitAmp G θ i i a)^2 + (unitAmp G θ i i d)^2 = 1 := by
  simp only [unitAmp, Zscale_a, Zscale_d, ite_true]
  exact unit_pair hamp

theorem clearC_active (θ : Params m) (i : Fin m) (hamp : active θ i) :
    active (clearC θ i) i := by
  rcases hamp with ha | hd
  · left
    simp [clearC, ha, Real.exp_ne_zero]
  · right
    simpa [clearC] using hd

theorem normalizeAt_row (G : Graph m n) (θ : Params m) (i : Fin m)
    (hlog : θ i e ≠ 0 ∨ θ i f ≠ 0)
    (hamp : i ∉ G.exposed → active θ i) : normalizedRow G (normalizeAt G θ i) i := by
  classical
  by_cases hi : i ∈ G.exposed
  · simp [normalizeAt, hi, normalizedRow]
  · have hl : clearC θ i i e ≠ 0 ∨ clearC θ i i f ≠ 0 := by
      simpa [clearC] using hlog
    have ha : active (unitLog G (clearC θ i) i) i := by
      simpa [active] using clearC_active θ i (hamp hi)
    refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
    · simp [normalizeAt, hi]
    · simpa [normalizeAt, hi] using unitLog_pair G (clearC θ i) i hl
    · simpa [normalizeAt, hi] using unitAmp_pair G (unitLog G (clearC θ i) i) i ha

theorem normalizeAt_before (G : Graph m n) (θ : Params m) (i j : Fin m)
    (h : j.val < i.val) : normalizeAt G θ i j = θ j := by
  classical
  unfold normalizeAt
  split_ifs
  · exact X_before θ i j _ h
  · calc
      unitAmp G (unitLog G (clearC θ i) i) i j = unitLog G (clearC θ i) i j :=
        Zscale_before G _ i j _ h
      _ = clearC θ i j := Y_before G _ i j _ h
      _ = θ j := X_before θ i j _ h

end EML
