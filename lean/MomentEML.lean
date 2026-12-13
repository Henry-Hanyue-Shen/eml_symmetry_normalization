import MomentImage
import SymmetrySemantics

namespace KAEML.MomentEML
open EML

def G : Graph 10 2 where
  left := ![.inl 0,.inl 1,.inl 0,.inl 1,.inr 0,.inr 0,.inr 1,.inl 0,.inr 6,.inr 7]
  right := ![.inl 0,.inl 1,.inl 0,.inl 1,.inr 3,.inr 2,.inr 3,.inr 5,.inl 0,.inr 8]
  left_before := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at h ⊢ <;> simp_all
  right_before := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at h ⊢ <;> simp_all
  exposed := {4,9}

noncomputable def θ : Params 10 := ![
  ![0,0,0,1,1,1],
  ![0,0,0,1,1,1],
  ![1,1,0,0,0,1],
  ![1,1,0,0,0,1],
  ![1,1,0,1,Real.exp (-1),0],
  ![1,2,0,-2,Real.exp (1/2),0],
  ![1,2,0,-2,Real.exp (1/2),0],
  ![0,0,0,1,1,1],
  ![1,1,0,0,0,1],
  ![1,1,0,1,Real.exp (-1),0]]

theorem rows (x : Fin 2 → ℝ) (hx : 0 ≤ x 0) (hy : 0 ≤ x 1) :
    eval G θ x 0 = Real.log (x 0+1) ∧
    eval G θ x 1 = Real.log (x 1+1) ∧
    eval G θ x 2 = Real.exp (x 0) ∧
    eval G θ x 3 = Real.exp (x 1) ∧
    eval G θ x 4 = x 0+x 1 ∧
    eval G θ x 5 = (x 0)^2 ∧
    eval G θ x 6 = (x 1)^2 ∧
    eval G θ x 7 = Real.log ((x 0)^2+1) ∧
    eval G θ x 8 = Real.exp ((x 1)^2) ∧
    eval G θ x 9 = (x 0)^2+(x 1)^2 := by
  have hx1 : 0 < x 0+1 := by linarith
  have hy1 : 0 < x 1+1 := by linarith
  have hs1 : 0 < (x 0)^2+1 := by positivity
  have h0 : eval G θ x 0 = Real.log (x 0+1) := by
    rw [show eval G θ x 0 = _ from evalWith_eq Real.log G θ x 0]
    change 0*Real.exp (0*x 0+0)+1*Real.log (1*x 0+1)=_
    simp
  have h1 : eval G θ x 1 = Real.log (x 1+1) := by
    rw [show eval G θ x 1 = _ from evalWith_eq Real.log G θ x 1]
    change 0*Real.exp (0*x 1+0)+1*Real.log (1*x 1+1)=_
    simp
  have h2 : eval G θ x 2 = Real.exp (x 0) := by
    rw [show eval G θ x 2 = _ from evalWith_eq Real.log G θ x 2]
    change 1*Real.exp (1*x 0+0)+0*Real.log (0*x 0+1)=_
    simp
  have h3 : eval G θ x 3 = Real.exp (x 1) := by
    rw [show eval G θ x 3 = _ from evalWith_eq Real.log G θ x 3]
    change 1*Real.exp (1*x 1+0)+0*Real.log (0*x 1+1)=_
    simp
  have h4 : eval G θ x 4 = x 0+x 1 := by
    rw [show eval G θ x 4 = _ from evalWith_eq Real.log G θ x 4]
    change 1*Real.exp (1*eval G θ x 0+0)+1*Real.log (Real.exp (-1)*eval G θ x 3+0)=_
    simp [h0,h3,Real.exp_log hx1,
      Real.log_mul (Real.exp_ne_zero (-1)) (Real.exp_ne_zero (x 1))]
    ring
  have h5 : eval G θ x 5 = (x 0)^2 := by
    rw [show eval G θ x 5 = _ from evalWith_eq Real.log G θ x 5]
    change 1*Real.exp (2*eval G θ x 0+0)+(-2)*Real.log (Real.exp (1/2)*eval G θ x 2+0)=_
    simp [h0,h2,
      Real.log_mul (Real.exp_ne_zero (1/2)) (Real.exp_ne_zero (x 0)),two_mul,Real.exp_add,Real.exp_log hx1]
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp,Real.log_exp]
    ring
  have h6 : eval G θ x 6 = (x 1)^2 := by
    rw [show eval G θ x 6 = _ from evalWith_eq Real.log G θ x 6]
    change 1*Real.exp (2*eval G θ x 1+0)+(-2)*Real.log (Real.exp (1/2)*eval G θ x 3+0)=_
    simp [h1,h3,
      Real.log_mul (Real.exp_ne_zero (1/2)) (Real.exp_ne_zero (x 1)),two_mul,Real.exp_add,Real.exp_log hy1]
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp,Real.log_exp]
    ring
  have h7 : eval G θ x 7 = Real.log ((x 0)^2+1) := by
    rw [show eval G θ x 7 = _ from evalWith_eq Real.log G θ x 7]
    change 0*Real.exp (0*x 0+0)+1*Real.log (1*eval G θ x 5+1)=_
    simp [h5]
  have h8 : eval G θ x 8 = Real.exp ((x 1)^2) := by
    rw [show eval G θ x 8 = _ from evalWith_eq Real.log G θ x 8]
    change 1*Real.exp (1*eval G θ x 6+0)+0*Real.log (0*x 0+1)=_
    simp [h6]
  have h9 : eval G θ x 9 = (x 0)^2+(x 1)^2 := by
    rw [show eval G θ x 9 = _ from evalWith_eq Real.log G θ x 9]
    change 1*Real.exp (1*eval G θ x 7+0)+1*Real.log (Real.exp (-1)*eval G θ x 8+0)=_
    simp [h7,h8,Real.exp_log hs1,
      Real.log_mul (Real.exp_ne_zero (-1)) (Real.exp_ne_zero ((x 1)^2))]
    ring
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

theorem positive (x : Fin 2 → ℝ) (hx : 0 ≤ x 0) (hy : 0 ≤ x 1) :
    ∀ i, 0 < logArg G θ x i := by
  rcases rows x hx hy with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  intro i
  fin_cases i
  · change 0 < 1*x 0+1; linarith
  · change 0 < 1*x 1+1; linarith
  · change 0 < 0*x 0+1; norm_num
  · change 0 < 0*x 1+1; norm_num
  · change 0 < Real.exp (-1)*eval G θ x 3+0; rw [h3]; positivity
  · change 0 < Real.exp (1/2)*eval G θ x 2+0; rw [h2]; positivity
  · change 0 < Real.exp (1/2)*eval G θ x 3+0; rw [h3]; positivity
  · change 0 < 1*eval G θ x 5+1; rw [h5]; positivity
  · change 0 < 0*x 0+1; norm_num
  · change 0 < Real.exp (-1)*eval G θ x 8+0; rw [h8]; positivity

theorem active : fullyActive G θ := by
  intro i _
  fin_cases i <;> norm_num [EML.active,θ,a,d]

theorem normalized_outputs (x : Fin 2 → ℝ) (hx : 0 ≤ x 0) (hy : 0 ≤ x 1) :
    eval G (normalize G θ) x 4 = x 0+x 1 ∧
    eval G (normalize G θ) x 9 = (x 0)^2+(x 1)^2 := by
  have hp : ValidOn G {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} θ :=
    fun x h => positive x h.1 h.2
  have hn := (normalize_uniform G _ θ hp active).2 x ⟨hx,hy⟩
  rcases rows x hx hy with ⟨_,_,_,_,h4,_,_,_,_,h9⟩
  exact ⟨(hn 4 (by simp [G])).trans h4,(hn 9 (by simp [G])).trans h9⟩

theorem actual_objective (w : ℝ) (x : Fin 2 → ℝ) (hx : 0 ≤ x 0) (hy : 0 ≤ x 1) :
    Moment.normalized w (eval G (normalize G θ) x 4) (eval G (normalize G θ) x 9) =
      Moment.objective w (x 0) (x 1) := by
  rw [(normalized_outputs x hx hy).1,(normalized_outputs x hx hy).2]
  rfl

theorem normalized_feature_image (s q : ℝ) :
    (∃ x : Fin 2 → ℝ, Moment.box (x 0) (x 1) ∧
      eval G (normalize G θ) x 4 = s ∧ eval G (normalize G θ) x 9 = q) ↔
      Moment.lens s q := by
  constructor
  · rintro ⟨x,hb,hs,hq⟩
    have ho := normalized_outputs x hb.1 hb.2.2.1
    rw [← hs,← hq,ho.1,ho.2]
    exact Moment.moments_in_lens _ _ hb
  · intro hl
    rcases Moment.lens_reconstruct s q hl with ⟨u,v,hb,hs,hq⟩
    have ho := normalized_outputs ![u,v] hb.1 hb.2.2.1
    exact ⟨![u,v],hb,ho.1.trans hs.symm,ho.2.trans hq.symm⟩

theorem bounded_minimum (w : ℝ) (hw : 1/2 ≤ w) :
    (∀ x : Fin 2 → ℝ, Moment.box (x 0) (x 1) →
      Moment.optimumValue w ≤ Moment.normalized w
        (eval G (normalize G θ) x 4) (eval G (normalize G θ) x 9)) ∧
    (∃ x : Fin 2 → ℝ, Moment.box (x 0) (x 1) ∧
      Moment.normalized w (eval G (normalize G θ) x 4)
        (eval G (normalize G θ) x 9) = Moment.optimumValue w) := by
  constructor
  · intro x hb
    rw [actual_objective w x hb.1 hb.2.2.1]
    exact Moment.family_global_lower w _ _ hw hb.1 hb.2.2.1
  · have ha := Moment.family_attainment w hw
    refine ⟨![Real.sqrt (Moment.optimumQ w),0],ha.1,?_⟩
    rw [actual_objective w _ ha.1.1 ha.1.2.2.1]
    exact ha.2

end KAEML.MomentEML
