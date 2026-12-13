import RegionalFixture

namespace KAEML.Regional.Fixture
open EML
open scoped BigOperators

def lam (i : Fin 3 × Fin 2) : ℝ :=
  if (i.1.val=1 ∧ i.2.val=0) ∨ (i.1.val=2 ∧ i.2.val=1) then 1 else 0
def M (j : Fin 3) : ℝ := if j.val=0 then 3 else 6
noncomputable def R (j : Fin 3) : ℝ := if j.val=0 then 1/100 else 0

theorem weighted_rhs (u v : ℝ) : dot lam (offsetB (ζ u v)) = -3/10+(u-v)/100 := by
  norm_num [dot,lam,offsetB,sign,ζ,f,Fin.coe_ofNat_eq_mod,Fintype.sum_prod_type,Fin.sum_univ_succ]
  ring

theorem weighted_residual (u v : ℝ) (j : Fin 3) :
    (∑ i,lam i*offsetA G (ζ u v) i j) = if j.val=0 then t u*(v-u)/100 else 0 := by
  fin_cases j <;>
    norm_num [lam,offsetA,sign,childCoeff,G,ζ,e,d,Fin.ext_iff,Fin.coe_ofNat_eq_mod,
      Fintype.sum_prod_type,Fin.sum_univ_succ] <;> ring

theorem bound_bounds (u v : ℝ) (h : rect u v) :
    dot lam (offsetB (ζ u v)) ≤ -29/100 ∧
      ∀ j, |∑ i,lam i*offsetA G (ζ u v) i j| ≤ R j := by
  have ht := t_bounds u v h
  rcases h with ⟨hu,hu1,hv,hv1⟩
  constructor
  · rw [weighted_rhs]; linarith
  · intro j; rw [weighted_residual]
    have hd : |v-u| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hta : |t u| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    by_cases hj : j.val=0
    · simp only [hj,if_true,R]
      rw [abs_div,abs_mul]
      norm_num
      calc |t u| * |v-u| / 100 ≤ (1:ℝ)*1/100 := by gcongr
           _ = 1/100 := by ring
    · simp [hj,R]

theorem patch_excluded : ∀ θ : Params 3, RawBox L U θ → normalize G θ ∉ Z := by
  apply regional_offset_exclusion G L U Z lam M R (-29/100) lower_pos
  · intro i; unfold lam; split_ifs <;> norm_num
  · intro j; unfold M; split_ifs <;> norm_num
  · rintro p ⟨u,v,h,rfl⟩ g hg j
    have hb := symmetry_bound u v h g hg
    by_cases hj : j=0
    · subst j; exact hb.2.2.1
    · have hjv : j.val ≠ 0 := by exact fun h => hj (Fin.ext h)
      simpa [M,hjv] using hb.2.2.2 j
  · rintro p ⟨u,v,h,rfl⟩; exact (bound_bounds u v h).1
  · rintro p ⟨u,v,h,rfl⟩; exact (bound_bounds u v h).2
  · norm_num [M,R,Fin.sum_univ_succ]

theorem individual_equation {c b : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b ≤ c) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ c*l=b := by
  refine ⟨b/c,div_nonneg hb hc.le,(div_le_one hc).mpr hbc,?_⟩
  field_simp

theorem individual_offsets_possible (u v : ℝ) (h : rect u v) :
    ∀ i ∈ ({1,2} : Finset (Fin 3)), ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      (ζ u v i e*t u)*l=ζ u v i f := by
  have ht := t_bounds u v h
  rcases h with ⟨hu,hu1,hv,hv1⟩
  intro i hi; fin_cases i <;> norm_num [Fin.ext_iff,Fin.coe_ofNat_eq_mod] at hi
  · change ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ((1+v/100)*t u)*l=3/10+u/100
    apply individual_equation (by linarith) (mul_pos (by linarith) (by linarith))
    have hp := mul_nonneg hv (show 0 ≤ t u by linarith); nlinarith
  · change ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ((1+u/100)*t u)*l=3/5+v/100
    apply individual_equation (by linarith) (mul_pos (by linarith) (by linarith))
    have hp := mul_nonneg hu (show 0 ≤ t u by linarith); nlinarith

def rawWitness : Params 3 := fun _ k => if k.val=2 ∨ k.val=5 then 0 else 1

theorem raw_feasible : RawBox L U rawWitness := by
  intro i
  refine ⟨?_,?_,?_⟩
  · intro k hk
    fin_cases k <;> norm_num [multiplicative,L,U,rawWitness,a,b,c,d,e,f,
      Fin.ext_iff,Fin.coe_ofNat_eq_mod] at hk ⊢
  · norm_num [L,U,rawWitness,c]
  · norm_num [rawWitness,f,Fin.coe_ofNat_eq_mod]

theorem raw_valid : ValidOn G {x : Fin 1 → ℝ | 1 ≤ x 0} rawWitness := by
  intro x hx; change 1 ≤ x 0 at hx
  have h0 : 0 < eval G rawWitness x 0 := by
    rw [show eval G rawWitness x 0 = _ from evalWith_eq Real.log G rawWitness x 0]
    change 0 < 1*Real.exp (1*x 0+0)+1*Real.log (1*x 0+0)
    simp only [one_mul,add_zero]
    linarith [Real.exp_pos (x 0),Real.log_nonneg hx]
  intro i; fin_cases i
  · change 0 < 1*x 0+0; linarith
  · change 0 < 1*eval G rawWitness x 0+0; linarith
  · change 0 < 1*eval G rawWitness x 0+0; linarith

end KAEML.Regional.Fixture
