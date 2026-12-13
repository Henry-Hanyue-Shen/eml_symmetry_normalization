import RegionalRows

namespace KAEML.Regional.Fixture
open EML
open scoped BigOperators

def G : Graph 3 1 where
  left := ![.inl 0,.inr 0,.inr 0]
  right := ![.inl 0,.inr 0,.inr 0]
  left_before := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at h ⊢ <;> simp_all
  right_before := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at h ⊢ <;> simp_all
  exposed := {1,2}

def rect (u v : ℝ) : Prop := 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1
noncomputable def t (u : ℝ) : ℝ := 7/10+u/10
noncomputable def ζ (u v : ℝ) : Params 3 := fun i k =>
  if k.val=0 then (if i.val=0 then Real.sqrt (1-(t u)^2) else 1)
  else if k.val=1 then 1
  else if k.val=2 then 0
  else if k.val=3 then (if i.val=0 then t u else 1)
  else if k.val=4 then (if i.val=0 then 1 else if i.val=1 then 1+v/100 else 1+u/100)
  else (if i.val=0 then 0 else if i.val=1 then 3/10+u/100 else 3/5+v/100)
def Z : Set (Params 3) := {p | ∃ u v, rect u v ∧ p=ζ u v}
noncomputable def L : Params 3 := fun _ k => if k.val=2 then -10 else 1/4
noncomputable def U : Params 3 := fun _ k => if k.val=2 then 10 else 4

theorem t_bounds (u v : ℝ) (h : rect u v) : 7/10 ≤ t u ∧ t u ≤ 4/5 := by
  rcases h with ⟨hu,hu1,hv,hv1⟩; unfold t; constructor <;> linarith

theorem root_amplitude_bounds (u v : ℝ) (h : rect u v) :
    1/2 ≤ Real.sqrt (1-(t u)^2) ∧ Real.sqrt (1-(t u)^2) ≤ 1 := by
  have ht := t_bounds u v h
  have hpos : 0 ≤ 1-(t u)^2 := by nlinarith
  have hs := Real.sq_sqrt hpos
  have hn := Real.sqrt_nonneg (1-(t u)^2)
  constructor <;> nlinarith

theorem normalized_patch (u v : ℝ) (h : rect u v) : normalized G (ζ u v) := by
  have ht := t_bounds u v h
  have hs := Real.sq_sqrt (show 0 ≤ 1-(t u)^2 by nlinarith)
  intro i
  fin_cases i <;> norm_num [normalizedRow,G,ζ,a,c,d,e,f,Fin.ext_iff,Fin.coe_ofNat_eq_mod]
  linarith

theorem magnitude_bounds (u v : ℝ) (h : rect u v) :
    ∀ i k, k ∈ multiplicative → 1/2 ≤ |ζ u v i k| ∧ |ζ u v i k| ≤ 2 := by
  have ht := t_bounds u v h
  have ha := root_amplitude_bounds u v h
  rcases h with ⟨hu,hu1,hv,hv1⟩
  intro i k hk
  fin_cases i <;> fin_cases k <;>
    norm_num [multiplicative,ζ,a,b,c,d,e,f,Fin.ext_iff,Fin.coe_ofNat_eq_mod,
      abs_of_nonneg (by linarith : 0 ≤ t u),
      abs_of_nonneg (by linarith : 0 ≤ 1+u/100),
      abs_of_nonneg (by linarith : 0 ≤ 1+v/100),
      abs_of_nonneg (Real.sqrt_nonneg (1-(t u)^2))] at hk ⊢ <;> constructor <;> linarith

theorem lower_pos : ∀ i k, k ∈ multiplicative → 0 < L i k := by
  intro i k hk
  fin_cases k <;> norm_num [multiplicative,L,a,b,c,d,e,f,Fin.ext_iff,Fin.coe_ofNat_eq_mod] at hk ⊢
theorem upper_pos : ∀ i k, k ∈ multiplicative → 0 < U i k := by
  intro i k hk
  fin_cases k <;> norm_num [multiplicative,U,a,b,c,d,e,f,Fin.ext_iff,Fin.coe_ofNat_eq_mod] at hk ⊢

theorem patch_valid (u v : ℝ) (h : rect u v) :
    ValidOn G {x : Fin 1 → ℝ | 1 ≤ x 0} (ζ u v) := by
  intro x hx
  change 1 ≤ x 0 at hx
  have ha := root_amplitude_bounds u v h
  have ht := t_bounds u v h
  have hy0 : 0 < eval G (ζ u v) x 0 := by
    rw [show eval G (ζ u v) x 0 = _ from evalWith_eq Real.log G (ζ u v) x 0]
    change 0 < Real.sqrt (1-(t u)^2)*Real.exp (1*x 0+0)+(t u)*Real.log (1*x 0+0)
    simp only [one_mul,add_zero]
    have he := mul_pos (show 0 < Real.sqrt (1-(t u)^2) by linarith) (Real.exp_pos (x 0))
    have hl := mul_nonneg (show 0 ≤ t u by linarith) (Real.log_nonneg hx)
    linarith
  rcases h with ⟨hu,hu1,hv,hv1⟩
  intro i; fin_cases i
  · change 0 < 1*x 0+0; linarith
  · change 0 < (1+v/100)*eval G (ζ u v) x 0+(3/10+u/100)
    have := mul_pos (show 0 < 1+v/100 by linarith) hy0; linarith
  · change 0 < (1+u/100)*eval G (ζ u v) x 0+(3/5+v/100)
    have := mul_pos (show 0 < 1+u/100 by linarith) hy0; linarith

theorem patch_injective : Function.Injective (fun p : ℝ × ℝ => ζ p.1 p.2) := by
  intro p q h
  have hu := congrFun (congrFun h 1) f
  have hv := congrFun (congrFun h 2) f
  change 3/10+p.1/100=3/10+q.1/100 at hu
  change 3/5+p.2/100=3/5+q.2/100 at hv
  exact Prod.ext (by linarith) (by linarith)

theorem continuous_patch : Continuous (fun p : ℝ × ℝ => ζ p.1 p.2) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro k
  fin_cases i <;> fin_cases k <;> simp [ζ,t,Fin.coe_ofNat_eq_mod] <;> fun_prop

theorem patch_compact : IsCompact Z := by
  have he : Z = (fun p : ℝ × ℝ => ζ p.1 p.2) '' Set.Icc (0,0) (1,1) := by
    ext z; constructor
    · rintro ⟨u,v,h,rfl⟩; exact ⟨(u,v),⟨⟨h.1,h.2.2.1⟩,⟨h.2.1,h.2.2.2⟩⟩,rfl⟩
    · rintro ⟨p,h,rfl⟩; exact ⟨p.1,p.2,⟨h.1.1,h.2.1,h.1.2,h.2.2⟩,rfl⟩
  rw [he]
  exact isCompact_Icc.image continuous_patch

theorem patch_nonempty : Z.Nonempty := ⟨ζ 0 0,0,0,by norm_num [rect],rfl⟩

theorem log_radius_le_three : logRadius (1/4) 4 (1/2) 2 ≤ 3 := by
  have h1 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have he : (8:ℝ) ≤ Real.exp 3 := calc
    (8:ℝ) = 2*2*2 := by norm_num
    _ ≤ Real.exp 1*Real.exp 1*Real.exp 1 := by gcongr
    _ = Real.exp 3 := by rw [←Real.exp_add,←Real.exp_add]; norm_num
  have hl : Real.log (8:ℝ) ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).mpr he
  have hp : 0 ≤ Real.log (8:ℝ) := Real.log_nonneg (by norm_num)
  have hi : Real.log (1/8:ℝ) = -Real.log 8 := by rw [one_div,Real.log_inv]
  norm_num [logRadius,hi,abs_of_nonneg hp,abs_of_nonpos (neg_nonpos.mpr hp)]
  exact hl

theorem symmetry_bound (u v : ℝ) (h : rect u v) (g : Symmetry 3)
    (hb : RawBox L U (act G g (ζ u v))) :
    (∀ i, |g i 2| ≤ 3) ∧ (∀ i, |g i 0| ≤ 6) ∧
    (|g 0 1| ≤ 3 ∧ ∀ i, |g i 1| ≤ 6) := by
  have he := uniform_exponent_bounds G L U (fun _ _ => 1/2) (fun _ _ => 2)
    (ζ u v) g (by intros; norm_num) lower_pos upper_pos (magnitude_bounds u v h) hb
  have hh : ∀ i k, k ∈ multiplicative → |exponent G g i k| ≤ 3 := by
    intro i k hk
    have hv := he i k hk
    have hk2 : k.val ≠ 2 := by
      fin_cases k <;> norm_num [multiplicative,a,b,d,e,Fin.ext_iff,Fin.coe_ofNat_eq_mod] at hk ⊢
    simp only [L,U,if_neg hk2] at hv
    exact hv.trans log_radius_le_three
  have ha := all_symmetry_bounds G g (fun _ => 3) (fun _ => 3) (fun _ => 3)
    (fun i => hh i d (by simp [multiplicative]))
    (fun i => hh i a (by simp [multiplicative]))
    (fun i => hh i e (by simp [multiplicative]))
  refine ⟨ha.1,by intro i; have hi := ha.2.1 i; norm_num at hi; exact hi,?_,?_⟩
  · simpa [G,pick] using ha.2.2 0
  · intro i; have hv := ha.2.2 i
    fin_cases i <;> norm_num [G,pick] at hv ⊢ <;> linarith

end KAEML.Regional.Fixture
