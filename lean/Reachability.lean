import Symmetry

namespace KAEML.Reachability

def objective (x y : ℝ) : ℝ := x^4 + y^4 + (x^2+y^2-1)^2
def feature (x y : ℝ) : Fin 3 → ℝ := ![x^2, y^2, x^2+y^2]
def relaxed (z : Fin 3 → ℝ) : ℝ := (z 0)^2 + (z 1)^2 + (z 2-1)^2
def square (x y : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1
def pairwise (z : Fin 3 → ℝ) : Prop := ∀ i j : Fin 3,
  ∃ x y : ℝ, square x y ∧ feature x y i = z i ∧ feature x y j = z j
def spurious : Fin 3 → ℝ := ![0,0,1]

theorem feature_objective (x y : ℝ) : relaxed (feature x y) = objective x y := by
  simp [relaxed, feature, objective]; ring

theorem square_identity (x y : ℝ) :
    objective x y - 1/3 = (x^2-y^2)^2/2 + 3/2*(x^2+y^2-2/3)^2 := by
  unfold objective; ring

theorem objective_lower (x y : ℝ) : 1/3 ≤ objective x y := by
  have h := square_identity x y
  nlinarith [sq_nonneg (x^2-y^2), sq_nonneg (x^2+y^2-2/3)]

theorem minimum_attained :
    square (Real.sqrt (1/3)) (Real.sqrt (1/3)) ∧
      objective (Real.sqrt (1/3)) (Real.sqrt (1/3)) = 1/3 := by
  have hs : (Real.sqrt (1/3 : ℝ))^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (1/3 : ℝ)
  have hu : Real.sqrt (1/3 : ℝ) ≤ 1 := by nlinarith
  refine ⟨⟨hn,hu,hn,hu⟩, ?_⟩
  have h := square_identity (Real.sqrt (1/3)) (Real.sqrt (1/3))
  rw [hs] at h
  norm_num at h ⊢
  linarith

theorem nonconvex_midpoint :
    objective (1/4) 0 > (objective 0 0 + objective (1/2) 0)/2 := by
  norm_num [objective]

theorem pairwise_spurious : pairwise spurious := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0,0,by norm_num [square, feature, spurious]⟩
  · exact ⟨0,0,by norm_num [square, feature, spurious]⟩
  · exact ⟨0,1,by norm_num [square, feature, spurious]⟩
  · exact ⟨0,0,by norm_num [square, feature, spurious]⟩
  · exact ⟨0,0,by norm_num [square, feature, spurious]⟩
  · exact ⟨1,0,by norm_num [square, feature, spurious]⟩
  · exact ⟨0,1,by norm_num [square, feature, spurious]⟩
  · exact ⟨1,0,by norm_num [square, feature, spurious]⟩
  · exact ⟨0,1,by norm_num [square, feature, spurious]⟩

theorem spurious_not_reachable : ¬ ∃ x y : ℝ, feature x y = spurious := by
  rintro ⟨x,y,h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [feature,spurious] at h0 h1 h2
  simp [h0,h1] at h2

theorem relaxed_nonnegative (z : Fin 3 → ℝ) : 0 ≤ relaxed z := by
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem pairwise_zero_min : pairwise spurious ∧ relaxed spurious = 0 ∧
    ∀ z, pairwise z → relaxed spurious ≤ relaxed z := by
  refine ⟨pairwise_spurious, by norm_num [relaxed,spurious], ?_⟩
  intro z _; simpa [relaxed,spurious] using relaxed_nonnegative z

/-- Universal fixed inner features must retain all input coordinates. -/
theorem universal_features_injective {n q : ℕ} (D : Set (Fin n → ℝ))
    (z : D → Fin q → ℝ)
    (hrep : ∀ f : D → ℝ, Continuous f →
      ∃ Φ : Fin q → ℝ → ℝ, ∀ x, f x = ∑ k, Φ k (z x k)) :
    Function.Injective z := by
  intro x y hxy
  apply Subtype.ext
  funext j
  rcases hrep (fun x => x.val j) ((continuous_apply j).comp continuous_subtype_val)
    with ⟨Φ,hΦ⟩
  rw [hΦ x, hΦ y, hxy]

end KAEML.Reachability
