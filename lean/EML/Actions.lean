import EML.Evaluation
import Mathlib.Tactic.Ring

namespace EML

noncomputable def X {m : ℕ} (θ : Params m) (i : Fin m) (t : ℝ) : Params m :=
  fun j k => if j = i ∧ k = a then Real.exp (-t) * θ j a
    else if j = i ∧ k = c then θ j c + t else θ j k

noncomputable def Y {m n : ℕ} (G : Graph m n) (θ : Params m)
    (i : Fin m) (t : ℝ) : Params m :=
  fun j k => if k = c then θ j c - (if G.left j = Sum.inr i then θ j b * θ i d * t else 0)
    else if k = e then (if j = i then Real.exp t * θ j e else θ j e)
    else if k = f then (if j = i then Real.exp t * θ j f else θ j f) -
      (if G.right j = Sum.inr i then θ j e * θ i d * t else 0)
    else θ j k

noncomputable def Zscale {m n : ℕ} (G : Graph m n) (θ : Params m)
    (i : Fin m) (s : ℝ) : Params m :=
  fun j k => if k = a ∨ k = d then (if j = i then s * θ j k else θ j k)
    else if k = b then (if G.left j = Sum.inr i then θ j b / s else θ j b)
    else if k = e then (if G.right j = Sum.inr i then θ j e / s else θ j e)
    else θ j k

noncomputable def Z {m n : ℕ} (G : Graph m n) (θ : Params m)
    (i : Fin m) (t : ℝ) : Params m := Zscale G θ i (Real.exp t)

@[simp] theorem X_a {m : ℕ} (θ : Params m) (i j : Fin m) (t : ℝ) :
    X θ i t j a = if j = i then Real.exp (-t) * θ j a else θ j a := by simp [X, a, c]
@[simp] theorem X_b {m : ℕ} (θ : Params m) (i j : Fin m) (t : ℝ) :
    X θ i t j b = θ j b := by simp [X, a, b, c]
@[simp] theorem X_c {m : ℕ} (θ : Params m) (i j : Fin m) (t : ℝ) :
    X θ i t j c = if j = i then θ j c + t else θ j c := by simp [X, a, c]
@[simp] theorem X_d {m : ℕ} (θ : Params m) (i j : Fin m) (t : ℝ) :
    X θ i t j d = θ j d := by simp [X, a, c, d]
@[simp] theorem X_e {m : ℕ} (θ : Params m) (i j : Fin m) (t : ℝ) :
    X θ i t j e = θ j e := by simp [X, a, c, e]
@[simp] theorem X_f {m : ℕ} (θ : Params m) (i j : Fin m) (t : ℝ) :
    X θ i t j f = θ j f := by simp [X, a, c, f]

@[simp] theorem Y_a {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (t : ℝ) :
    Y G θ i t j a = θ j a := by simp [Y, a, c, e, f]
@[simp] theorem Y_b {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (t : ℝ) :
    Y G θ i t j b = θ j b := by simp [Y, b, c, e, f]
@[simp] theorem Y_c {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (t : ℝ) :
    Y G θ i t j c = θ j c - (if G.left j = Sum.inr i then θ j b * θ i d * t else 0) := by
  simp [Y]
@[simp] theorem Y_d {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (t : ℝ) :
    Y G θ i t j d = θ j d := by simp [Y, d, c, e, f]
@[simp] theorem Y_e {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (t : ℝ) :
    Y G θ i t j e = if j = i then Real.exp t * θ j e else θ j e := by simp [Y, c, e]
@[simp] theorem Y_f {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (t : ℝ) :
    Y G θ i t j f = (if j = i then Real.exp t * θ j f else θ j f) -
      (if G.right j = Sum.inr i then θ j e * θ i d * t else 0) := by simp [Y, c, e, f]

@[simp] theorem Zscale_a {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (s : ℝ) :
    Zscale G θ i s j a = if j = i then s * θ j a else θ j a := by simp [Zscale]
@[simp] theorem Zscale_b {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (s : ℝ) :
    Zscale G θ i s j b = if G.left j = Sum.inr i then θ j b / s else θ j b := by simp [Zscale, a, b, d]
@[simp] theorem Zscale_c {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (s : ℝ) :
    Zscale G θ i s j c = θ j c := by simp [Zscale, a, b, c, d, e]
@[simp] theorem Zscale_d {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (s : ℝ) :
    Zscale G θ i s j d = if j = i then s * θ j d else θ j d := by simp [Zscale]
@[simp] theorem Zscale_e {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (s : ℝ) :
    Zscale G θ i s j e = if G.right j = Sum.inr i then θ j e / s else θ j e := by simp [Zscale, a, b, d, e]
@[simp] theorem Zscale_f {m n : ℕ} (G : Graph m n) (θ : Params m) (i j : Fin m) (s : ℝ) :
    Zscale G θ i s j f = θ j f := by simp [Zscale, a, b, d, e, f]

@[simp] theorem X_zero {m : ℕ} (θ : Params m) (i : Fin m) : X θ i 0 = θ := by
  funext j k
  simp only [X, neg_zero, Real.exp_zero, one_mul, add_zero]
  split_ifs <;> simp_all

@[simp] theorem Y_zero {m n : ℕ} (G : Graph m n) (θ : Params m) (i : Fin m) :
    Y G θ i 0 = θ := by
  funext j k
  simp only [Y, Real.exp_zero, one_mul, mul_zero, ite_self, sub_zero]
  split_ifs <;> simp_all

@[simp] theorem Zscale_one {m n : ℕ} (G : Graph m n) (θ : Params m) (i : Fin m) :
    Zscale G θ i 1 = θ := by
  funext j k
  simp only [Zscale, one_mul, div_one, ite_self]
  split_ifs <;> simp_all

@[simp] theorem Z_zero {m n : ℕ} (G : Graph m n) (θ : Params m) (i : Fin m) :
    Z G θ i 0 = θ := by simp [Z]

end EML
