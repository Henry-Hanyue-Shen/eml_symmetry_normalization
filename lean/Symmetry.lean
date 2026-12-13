import EML.NormalizationTheorem
import Mathlib.Tactic

namespace KAEML
open EML

abbrev Symmetry (m : ℕ) := Fin m → Fin 3 → ℝ

def pick {m n : ℕ} (v : Sum (Fin n) (Fin m)) (w : Fin m → ℝ) : ℝ :=
  match v with
  | .inl _ => 0
  | .inr j => w j

noncomputable def act {m n : ℕ} (G : Graph m n) (g : Symmetry m)
    (θ : Params m) : Params m := fun i k =>
  if k = a then Real.exp (g i 2 - g i 0) * θ i a
  else if k = b then Real.exp (-pick (G.left i) (fun j => g j 2)) * θ i b
  else if k = c then θ i c + g i 0 - θ i b * pick (G.left i) (fun j => θ j d * g j 1)
  else if k = d then Real.exp (g i 2) * θ i d
  else if k = e then Real.exp (g i 1 - pick (G.right i) (fun j => g j 2)) * θ i e
  else Real.exp (g i 1) * (θ i f - θ i e * pick (G.right i) (fun j => θ j d * g j 1))

def Admissible {m n : ℕ} (G : Graph m n) (g : Symmetry m) : Prop :=
  ∀ i ∈ G.exposed, g i 1 = 0 ∧ g i 2 = 0

theorem act_zero {m n : ℕ} (G : Graph m n) (θ : Params m) : act G 0 θ = θ := by
  funext i k
  fin_cases k <;> cases hl : G.left i <;> cases hr : G.right i <;> simp [act, pick, hl, hr, a, b, c, d, e, f]

@[simp] theorem act_a {m n : ℕ} (G : Graph m n) (g : Symmetry m) (θ : Params m) (i : Fin m) :
    act G g θ i a = Real.exp (g i 2 - g i 0) * θ i a := by simp [act, a]
@[simp] theorem act_b {m n : ℕ} (G : Graph m n) (g : Symmetry m) (θ : Params m) (i : Fin m) :
    act G g θ i b = Real.exp (-pick (G.left i) (fun j => g j 2)) * θ i b := by simp [act, a, b]
@[simp] theorem act_c {m n : ℕ} (G : Graph m n) (g : Symmetry m) (θ : Params m) (i : Fin m) :
    act G g θ i c = θ i c + g i 0 - θ i b * pick (G.left i) (fun j => θ j d * g j 1) := by simp [act, a, b, c]
@[simp] theorem act_d {m n : ℕ} (G : Graph m n) (g : Symmetry m) (θ : Params m) (i : Fin m) :
    act G g θ i d = Real.exp (g i 2) * θ i d := by simp [act, a, b, c, d]
@[simp] theorem act_e {m n : ℕ} (G : Graph m n) (g : Symmetry m) (θ : Params m) (i : Fin m) :
    act G g θ i e = Real.exp (g i 1 - pick (G.right i) (fun j => g j 2)) * θ i e := by simp [act, a, b, c, d, e]
@[simp] theorem act_f {m n : ℕ} (G : Graph m n) (g : Symmetry m) (θ : Params m) (i : Fin m) :
    act G g θ i f = Real.exp (g i 1) * (θ i f - θ i e * pick (G.right i) (fun j => θ j d * g j 1)) := by simp [act, a, b, c, d, e, f]

theorem pick_add {m n : ℕ} (v : Sum (Fin n) (Fin m)) (w z : Fin m → ℝ) :
    pick v (fun j => w j + z j) = pick v w + pick v z := by cases v <;> simp [pick]

theorem pick_d_act {m n : ℕ} (G : Graph m n) (g h : Symmetry m) (θ : Params m)
    (v : Sum (Fin n) (Fin m)) :
    pick v (fun j => act G g θ j d * h j 1) =
      Real.exp (pick v (fun j => g j 2)) * pick v (fun j => θ j d * h j 1) := by
  cases v <;> simp [pick, act_d, mul_assoc]

theorem act_add {m n : ℕ} (G : Graph m n) (g h : Symmetry m) (θ : Params m) :
    act G h (act G g θ) = act G (g + h) θ := by
  funext i k
  fin_cases k
  · change act G h (act G g θ) i a = act G (g+h) θ i a
    rw [act_a, act_a, act_a]
    simp only [Pi.add_apply]
    simp [Real.exp_sub, Real.exp_add]
    ring
  · change act G h (act G g θ) i b = act G (g+h) θ i b
    rw [act_b, act_b, act_b]
    cases hl : G.left i <;> simp [pick, hl, Real.exp_neg, Real.exp_add] <;> ring
  · change act G h (act G g θ) i c = act G (g+h) θ i c
    rw [act_c, act_c, act_c, act_b, pick_d_act]
    cases hl : G.left i <;> simp [pick, hl, Real.exp_neg, Real.exp_add] <;>
      (try field_simp [Real.exp_ne_zero]) <;> ring
  · change act G h (act G g θ) i d = act G (g+h) θ i d
    rw [act_d, act_d, act_d]
    simp only [Pi.add_apply, Real.exp_add]
    ring
  · change act G h (act G g θ) i e = act G (g+h) θ i e
    rw [act_e, act_e, act_e]
    cases hr : G.right i <;> simp [pick, hr, Real.exp_sub, Real.exp_add] <;> ring
  · change act G h (act G g θ) i f = act G (g+h) θ i f
    rw [act_f, act_f, act_f, act_e, pick_d_act]
    cases hr : G.right i <;> simp [pick, hr, Real.exp_sub, Real.exp_add] <;>
      (try field_simp [Real.exp_ne_zero]) <;> ring

theorem act_comm {m n : ℕ} (G : Graph m n) (g h : Symmetry m) (θ : Params m) :
    act G h (act G g θ) = act G g (act G h θ) := by
  rw [act_add, act_add, add_comm]

theorem unit_scale {u v t : ℝ} (hu : u^2 + v^2 = 1)
    (ht : (Real.exp t * u)^2 + (Real.exp t * v)^2 = 1) : t = 0 := by
  have hs : (Real.exp t)^2 = 1 := calc
    (Real.exp t)^2 = (Real.exp t)^2 * (u^2+v^2) := by rw [hu]; ring
    _ = (Real.exp t*u)^2 + (Real.exp t*v)^2 := by ring
    _ = 1 := ht
  have he : Real.exp t = 1 := by nlinarith [Real.exp_pos t]
  exact Real.exp_injective (by simpa using he)

/-- A normalized point cannot be moved to another normalized point by a nonzero admissible symmetry. -/
theorem normalized_unique {m n : ℕ} (G : Graph m n) (g : Symmetry m) (θ : Params m)
    (hg : Admissible G g) (hθ : normalized G θ) (hT : normalized G (act G g θ)) : g = 0 := by
  have H : ∀ k : ℕ, ∀ i : Fin m, i.val < k → g i 0 = 0 ∧ g i 1 = 0 ∧ g i 2 = 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hik : i.val < k
      · exact ih i hik
      have hik' : i.val = k := by omega
      have hl : pick (G.left i) (fun j => θ j d * g j 1) = 0 := by
        cases hv : G.left i with
        | inl v => simp [pick, hv]
        | inr j =>
          have hj := ih j (by have := G.left_before i j hv; omega)
          simp [pick, hv, hj.2.1]
      have hr : pick (G.right i) (fun j => θ j d * g j 1) = 0 := by
        cases hv : G.right i with
        | inl v => simp [pick, hv]
        | inr j =>
          have hj := ih j (by have := G.right_before i j hv; omega)
          simp [pick, hv, hj.2.1]
      have hz : pick (G.right i) (fun j => g j 2) = 0 := by
        cases hv : G.right i with
        | inl v => simp [pick, hv]
        | inr j =>
          have hj := ih j (by have := G.right_before i j hv; omega)
          simp [pick, hv, hj.2.2]
      have h0 : g i 0 = 0 := by
        have hc := (hT i).1
        simpa [act_c, hl, (hθ i).1] using hc
      refine ⟨h0, ?_⟩
      by_cases he : i ∈ G.exposed
      · exact hg i he
      · constructor
        · apply unit_scale ((hθ i).2 he).1
          simpa [act_e, act_f, hz, hr] using ((hT i).2 he).1
        · apply unit_scale ((hθ i).2 he).2
          simpa [act_a, act_d, h0] using ((hT i).2 he).2
  funext i k
  have hi := H m i i.isLt
  fin_cases k <;> simp_all

end KAEML
