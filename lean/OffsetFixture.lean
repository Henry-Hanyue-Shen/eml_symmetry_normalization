import SymmetryOneSided

namespace KAEML.OffsetFixture
open EML

def G : Graph 3 1 where
  left := ![.inl 0,.inr 0,.inr 1]
  right := ![.inl 0,.inr 0,.inr 1]
  left_before := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at h ⊢ <;> simp_all
  right_before := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at h ⊢ <;> simp_all
  exposed := {2}
noncomputable def ζ : Params 3 := fun _ k =>
  if k.val=0 then 3/5 else if k.val=1 then 1/10 else if k.val=2 then 0
  else if k.val=3 then 4/5 else if k.val=4 then 3/5 else 4/5
noncomputable def L : Params 3 := fun _ k => if k.val=2 then -1 else 1/100
noncomputable def U : Params 3 := fun _ k => if k.val=2 then 1 else 2

@[simp] theorem za (i : Fin 3) : ζ i a = 3/5 := rfl
@[simp] theorem zb (i : Fin 3) : ζ i b = 1/10 := rfl
@[simp] theorem zc (i : Fin 3) : ζ i c = 0 := rfl
@[simp] theorem zd (i : Fin 3) : ζ i d = 4/5 := rfl
@[simp] theorem ze (i : Fin 3) : ζ i e = 3/5 := rfl
@[simp] theorem zf (i : Fin 3) : ζ i f = 4/5 := rfl

theorem normalized : EML.normalized G ζ := by
  intro i
  fin_cases i <;> norm_num [normalizedRow,G,Fin.ext_iff,Fin.coe_ofNat_eq_mod]

theorem gate_lower (u v : ℝ) (hu : 3/5 ≤ u) (hv : 3/5 ≤ v) :
    3/5 ≤ (3/5)*Real.exp ((1/10)*u)+(4/5)*Real.log ((3/5)*v+4/5) := by
  have he : (1:ℝ) ≤ Real.exp ((1/10)*u) := by
    have hh := Real.exp_le_exp.mpr (show 0 ≤ (1/10)*u by linarith)
    simpa using hh
  have hl : 0 < Real.log ((3/5)*v+4/5) := Real.log_pos (by linarith)
  nlinarith

theorem valid : ValidOn G {x : Fin 1 → ℝ | 1 ≤ x 0} ζ := by
  intro x hx
  change 1 ≤ x 0 at hx
  have h0 : 3/5 ≤ eval G ζ x 0 := by
    rw [show eval G ζ x 0 = _ from evalWith_eq Real.log G ζ x 0]
    change 3/5 ≤ (3/5)*Real.exp ((1/10)*x 0+0)+(4/5)*Real.log ((3/5)*x 0+4/5)
    simpa using gate_lower (x 0) (x 0) (by linarith) (by linarith)
  have h1 : 3/5 ≤ eval G ζ x 1 := by
    rw [show eval G ζ x 1 = _ from evalWith_eq Real.log G ζ x 1]
    change 3/5 ≤ (3/5)*Real.exp ((1/10)*eval G ζ x 0+0)+(4/5)*Real.log ((3/5)*eval G ζ x 0+4/5)
    simpa using gate_lower (eval G ζ x 0) (eval G ζ x 0) h0 h0
  intro i
  fin_cases i
  · change 0 < (3/5)*x 0+4/5; linarith
  · change 0 < (3/5)*eval G ζ x 0+4/5; linarith
  · change 0 < (3/5)*eval G ζ x 1+4/5; linarith

theorem nonzero : ∀ i k, k ∈ multiplicative → ζ i k ≠ 0 := by
  intro i k hk
  fin_cases k <;> norm_num [multiplicative,ζ,a,b,c,d,e,f,Fin.ext_iff,Fin.coe_ofNat_eq_mod] at hk ⊢
theorem lower_pos : ∀ i k, k ∈ multiplicative → 0 < L i k := by
  intro i k hk
  fin_cases k <;> norm_num [multiplicative,L,a,b,c,d,e,f,Fin.ext_iff,Fin.coe_ofNat_eq_mod] at hk ⊢
theorem upper_pos : ∀ i k, k ∈ multiplicative → 0 < U i k := by
  intro i k _
  fin_cases k <;> norm_num [U,c]

theorem actual_signed_feasible : RawSigned L U ζ (fun _ => 1) (fun _ => 2/5) := by
  constructor
  · intro i
    constructor
    · intro k hk
      fin_cases k <;> norm_num [multiplicative,L,U,ζ,a,b,c,d,e,f,Fin.ext_iff,Fin.coe_ofNat_eq_mod,abs_div] at hk ⊢
    · norm_num [L,U,ζ,c]
  · intro i; norm_num

theorem actual_cone_feasible : ConeLift G L U ζ (fun _ => 1) (fun _ => 2/5) 0 := by
  apply (signed_lift_iff G L U ζ _ _ 0 nonzero lower_pos upper_pos).mp
  rw [act_zero]
  exact ⟨admissible_zero G,actual_signed_feasible⟩

theorem no_zero_offset_orbit (g : Symmetry 3) : act G g ζ 0 f ≠ 0 := by
  simp [act_f,G,pick,Real.exp_ne_zero]

noncomputable def endSymmetry : Symmetry 3 := fun i q =>
  if q.val=1 then (if i.val=0 then 5/4 else if i.val=1 then 2*Real.log 2 else 0) else 0

theorem endpoint_facts : Admissible G endSymmetry ∧ act G endSymmetry ζ 1 f = 4/5 ∧
    act G ((1/2 : ℝ) • endSymmetry) ζ 1 f = 1 := by
  have h2 : Real.exp (2*Real.log (2:ℝ))=4 := by
    rw [two_mul,Real.exp_add,Real.exp_log (by norm_num)]; norm_num
  have hmid : (1/2:ℝ)*(2*Real.log 2)=Real.log 2 := by ring
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hi2 : i=2 := by simpa [G] using hi
    subst i; norm_num [endSymmetry]
  · norm_num [act_f,G,pick,endSymmetry,h2]
  · norm_num [act_f,G,pick,endSymmetry,Pi.smul_apply,smul_eq_mul,hmid,
      Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem actual_upper_offset_nonconvex :
    ¬Convex ℝ {g : Symmetry 3 | Admissible G g ∧ act G g ζ 1 f ≤ 4/5} := by
  intro hc
  have hz : (0 : Symmetry 3) ∈ {g | Admissible G g ∧ act G g ζ 1 f ≤ 4/5} := by
    refine ⟨admissible_zero G,?_⟩; norm_num [act_zero]
  have he : endSymmetry ∈ {g | Admissible G g ∧ act G g ζ 1 f ≤ 4/5} :=
    ⟨endpoint_facts.1,le_of_eq endpoint_facts.2.1⟩
  have hm := hc hz he (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_zero,zero_add,Set.mem_setOf_eq] at hm
  have hb := hm.2
  rw [endpoint_facts.2.2] at hb
  norm_num at hb

end KAEML.OffsetFixture
