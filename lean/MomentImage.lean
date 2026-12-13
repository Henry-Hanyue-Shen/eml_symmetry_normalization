import Reachability
import Mathlib.Analysis.Convex.Hull

namespace KAEML.Moment

def box (x y : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1
def image : Set (ℝ × ℝ) := {p | ∃ x y, box x y ∧ p = (x+y,x^2+y^2)}
def lens (s q : ℝ) : Prop := 0 ≤ s ∧ s ≤ 2 ∧ s^2 ≤ 2*q ∧
  q ≤ s^2 ∧ q ≤ s^2-2*s+2

theorem moments_in_lens (x y : ℝ) (hb : box x y) : lens (x+y) (x^2+y^2) := by
  rcases hb with ⟨hx,hx1,hy,hy1⟩
  unfold lens
  refine ⟨by linarith,by linarith,?_,?_,?_⟩
  · nlinarith [sq_nonneg (x-y)]
  · nlinarith [mul_nonneg hx hy]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]

theorem lens_reconstruct (s q : ℝ) (hl : lens s q) :
    ∃ x y, box x y ∧ s=x+y ∧ q=x^2+y^2 := by
  rcases hl with ⟨hs,hs2,hlo,hu,hu2⟩
  let r := Real.sqrt (2*q-s^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2=2*q-s^2 := Real.sq_sqrt (by linarith)
  have hrs : r ≤ s := (sq_le_sq₀ hr hs).mp (by nlinarith)
  have hrb : r ≤ 2-s := (sq_le_sq₀ hr (by linarith)).mp (by nlinarith)
  refine ⟨(s+r)/2,(s-r)/2,⟨by linarith,by linarith,by linarith,by linarith⟩,
    by ring,?_⟩
  nlinarith

theorem exact_image (s q : ℝ) : (s,q) ∈ image ↔ lens s q := by
  constructor
  · rintro ⟨x,y,hb,hp⟩
    have hs := congrArg Prod.fst hp
    have hq := congrArg Prod.snd hp
    simp only at hs hq
    rw [hs,hq]
    exact moments_in_lens x y hb
  · intro hl
    rcases lens_reconstruct s q hl with ⟨x,y,hb,hs,hq⟩
    exact ⟨x,y,hb,by simp [hs,hq]⟩

def objective (w x y : ℝ) : ℝ := (x+y)^2 + w*(x^2+y^2-1)^2
def normalized (w s q : ℝ) : ℝ := s^2 + w*(q-1)^2
noncomputable def optimumQ (w : ℝ) : ℝ := 1-1/(2*w)
noncomputable def optimumValue (w : ℝ) : ℝ := 1-1/(4*w)

theorem bound_identity (w x y : ℝ) (hw : w ≠ 0) :
    objective w x y - optimumValue w = w*(x^2+y^2-optimumQ w)^2 + 2*x*y := by
  unfold objective optimumValue optimumQ
  field_simp
  <;> ring

theorem family_global_lower (w x y : ℝ) (hw : 1/2 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    optimumValue w ≤ objective w x y := by
  have hp : 0 < w := by linarith
  have hi := bound_identity w x y hp.ne'
  have hn := mul_nonneg hp.le (sq_nonneg (x^2+y^2-optimumQ w))
  nlinarith [mul_nonneg hx hy]

theorem optimumQ_bounds (w : ℝ) (hw : 1/2 ≤ w) : 0 ≤ optimumQ w ∧ optimumQ w ≤ 1 := by
  have hp : 0 < 2*w := by linarith
  have hu : 1/(2*w) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hl := div_nonneg (by norm_num : (0:ℝ)≤1) hp.le
  unfold optimumQ; constructor <;> linarith

theorem family_attainment (w : ℝ) (hw : 1/2 ≤ w) :
    box (Real.sqrt (optimumQ w)) 0 ∧
      objective w (Real.sqrt (optimumQ w)) 0 = optimumValue w := by
  have hb := optimumQ_bounds w hw
  have hs := Real.sq_sqrt hb.1
  have hn := Real.sqrt_nonneg (optimumQ w)
  have hu : Real.sqrt (optimumQ w) ≤ 1 := by nlinarith
  refine ⟨⟨hn,hu,by norm_num,by norm_num⟩,?_⟩
  have hi := bound_identity w (Real.sqrt (optimumQ w)) 0 (by linarith)
  rw [hs] at hi
  simp only [zero_pow (by decide : 2≠0), add_zero, sub_self, sq, mul_zero] at hi
  linarith

theorem family_nonconvex (w : ℝ) (hw : 0 < w) :
    (objective w 1 0 + objective w 0 1)/2 < objective w (1/2) (1/2) := by
  simp [objective]
  nlinarith

theorem image_below_diagonal : image ⊆ {p : ℝ × ℝ | p.2 ≤ p.1} := by
  rintro p ⟨x,y,hb,rfl⟩
  rcases hb with ⟨hx,hx1,hy,hy1⟩
  change x^2+y^2 ≤ x+y
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1), mul_nonneg hy (sub_nonneg.mpr hy1)]

theorem hull_below_diagonal : convexHull ℝ image ⊆ {p : ℝ × ℝ | p.2 ≤ p.1} := by
  apply convexHull_min image_below_diagonal
  intro x hx y hy α β hα hβ _
  change α*x.2+β*y.2 ≤ α*x.1+β*y.1
  exact add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)

theorem convex_relax_identity (w s q : ℝ) (hw : 1+w ≠ 0) :
    normalized w s q - w/(1+w) = (s-w/(1+w))^2 + w*(q-w/(1+w))^2 +
      2*(w/(1+w))*(s-q) := by
  unfold normalized
  field_simp
  <;> ring

theorem convex_hull_lower (w : ℝ) (hw : 0 < w) (p : ℝ × ℝ)
    (hp : p ∈ convexHull ℝ image) : w/(1+w) ≤ normalized w p.1 p.2 := by
  have hdiag := hull_below_diagonal hp
  have hden : 0 < 1+w := by linarith
  have hratio : 0 ≤ w/(1+w) := div_nonneg hw.le hden.le
  have hi := convex_relax_identity w p.1 p.2 hden.ne'
  have h1 := sq_nonneg (p.1-w/(1+w))
  have h2 := mul_nonneg hw.le (sq_nonneg (p.2-w/(1+w)))
  have h3 := mul_nonneg hratio (sub_nonneg.mpr hdiag)
  linarith

theorem diagonal_in_hull (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : (t,t) ∈ convexHull ℝ image := by
  have h0 : ((0,0) : ℝ × ℝ) ∈ convexHull ℝ image := subset_convexHull ℝ image
    ⟨0,0,by norm_num [box],by norm_num⟩
  have h1 : ((1,1) : ℝ × ℝ) ∈ convexHull ℝ image := subset_convexHull ℝ image
    ⟨1,0,by norm_num [box],by norm_num⟩
  have hc := convex_convexHull ℝ image h0 h1 (sub_nonneg.mpr ht1) ht (by ring : 1-t+t=1)
  change ((1-t)*0+t*1,(1-t)*0+t*1) ∈ convexHull ℝ image at hc
  simpa using hc

theorem convex_hull_attainment (w : ℝ) (hw : 0 < w) :
    (w/(1+w),w/(1+w)) ∈ convexHull ℝ image ∧
      normalized w (w/(1+w)) (w/(1+w)) = w/(1+w) := by
  have hp : 0 < 1+w := by linarith
  refine ⟨diagonal_in_hull _ (div_nonneg hw.le hp.le) ((div_le_one hp).mpr (by linarith)),?_⟩
  have hi := convex_relax_identity w (w/(1+w)) (w/(1+w)) hp.ne'
  simp only [sub_self, zero_pow (by decide : 2≠0), mul_zero, add_zero] at hi
  linarith

theorem strict_convex_hull_gap (w : ℝ) (hw : 1/2 ≤ w) : w/(1+w) < optimumValue w := by
  have hp : 0 < w := by linarith
  have hd : 0 < 1+w := by linarith
  have hid : optimumValue w-w/(1+w) = (3*w-1)/(4*w*(1+w)) := by
    unfold optimumValue
    field_simp
    <;> ring
  apply sub_pos.mp
  rw [hid]
  exact div_pos (by linarith) (mul_pos (mul_pos (by norm_num) hp) hd)

end KAEML.Moment
