import EML.FamilyActions
import EML.StabilizedRank

namespace EML

variable {m n : ℕ}

abbrev XZCoords (G : Graph m n) (θ : Params m) := XZIndex G θ → ℝ

def XZembed (G : Graph m n) (θ : Params m) : XZIndex G θ → GenIndex G θ
  | .inl i => .inl i
  | .inr i => .inr (.inr i)

def XZextend (G : Graph m n) (θ : Params m) (p : XZCoords G θ) : SymmetryCoords G θ
  | .inl i => p (.inl i)
  | .inr (.inl _) => 0
  | .inr (.inr i) => p (.inr i)

noncomputable def XZsingle (G : Graph m n) (θ : Params m) (s : XZIndex G θ) (t : ℝ) :
    XZCoords G θ := fun r => if r=s then t else 0

noncomputable def XZfamily (G : Graph m n) (θ : Params m) (p : XZCoords G θ) : Params m :=
  symmetryFamily G θ (XZextend G θ p)

@[simp] theorem XZextend_zero (G : Graph m n) (θ : Params m) : XZextend G θ 0 = 0 := by
  funext s
  rcases s with i | (i | i) <;> rfl

@[simp] theorem XZsingle_zero (G : Graph m n) (θ : Params m) (s : XZIndex G θ) :
    XZsingle G θ s 0 = 0 := by funext r; simp [XZsingle]

@[simp] theorem XZfamily_zero (G : Graph m n) (θ : Params m) : XZfamily G θ 0 = θ := by
  simp [XZfamily]

theorem XZextend_contDiff (G : Graph m n) (θ : Params m) : ContDiff ℝ ⊤ (XZextend G θ) := by
  apply contDiff_pi.mpr
  intro s
  rcases s with i | (i | i)
  · exact contDiff_apply ℝ ℝ (Sum.inl i : XZIndex G θ)
  · exact contDiff_const
  · exact contDiff_apply ℝ ℝ (Sum.inr i : XZIndex G θ)

theorem XZfamily_contDiff (G : Graph m n) (θ : Params m) : ContDiff ℝ ⊤ (XZfamily G θ) :=
  (symmetryFamily_contDiff G θ).comp (XZextend_contDiff G θ)

theorem XZextend_single (G : Graph m n) (θ : Params m) (s : XZIndex G θ) (t : ℝ) :
    XZextend G θ (XZsingle G θ s t) = singleSymmetry G θ (XZembed G θ s) t := by
  classical
  funext r
  rcases r with i | (i | i) <;> rcases s with j | j <;>
    simp [XZextend,XZsingle,singleSymmetry,XZembed]

theorem XZsingle_hasDerivAt (G : Graph m n) (θ : Params m) (s : XZIndex G θ) :
    HasDerivAt (XZsingle G θ s) (XZsingle G θ s 1) 0 := by
  classical
  apply hasDerivAt_pi.mpr
  intro r
  by_cases hr : r=s
  · simpa [XZsingle,hr] using hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)
  · simpa [XZsingle,hr] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem XZfamily_fderiv_single (G : Graph m n) (θ : Params m) (s : XZIndex G θ) :
    fderiv ℝ (XZfamily G θ) 0 (XZsingle G θ s 1) = XZgenerator G θ s := by
  have hf : Differentiable ℝ (XZfamily G θ) := (XZfamily_contDiff G θ).differentiable (by simp)
  have hfd : HasFDerivAt (XZfamily G θ) (fderiv ℝ (XZfamily G θ) 0)
      (XZsingle G θ s 0) := by simpa using (hf (0 : XZCoords G θ)).hasFDerivAt
  have ha := hfd.comp_hasDerivAt 0 (XZsingle_hasDerivAt G θ s)
  have heq : generator G θ (XZembed G θ s) = XZgenerator G θ s := by cases s <;> rfl
  have hb : HasDerivAt (fun t => XZfamily G θ (XZsingle G θ s t)) (XZgenerator G θ s) 0 := by
    simpa only [XZfamily,XZextend_single,symmetryFamily_single,heq] using
      symmetryAction_deriv G θ (XZembed G θ s)
  exact ha.unique hb

theorem XZfamily_deriv_injective (G : Graph m n) (θ : Params m) :
    Function.Injective (fderiv ℝ (XZfamily G θ) 0) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  have hrepr : ∑ s, w s • XZsingle G θ s 1 = w := by
    funext r
    simp [XZsingle,Finset.sum_apply,eq_comm]
  have hzero : ∑ s, w s • XZgenerator G θ s = 0 := by
    calc
      ∑ s, w s • XZgenerator G θ s = fderiv ℝ (XZfamily G θ) 0
          (∑ s, w s • XZsingle G θ s 1) := by
        simp only [map_sum,map_smul,XZfamily_fderiv_single]
      _ = fderiv ℝ (XZfamily G θ) 0 w := congrArg _ hrepr
      _ = 0 := hw
  have hh := Fintype.linearIndependent_iff.mp (XZgenerator_linearIndependent G θ) w hzero
  funext s
  exact hh s

theorem runSymmetrys_XZ_outputs {N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (ss : List (GenIndex G θ))
    (p : XZCoords G θ) (η : Params m) :
    outputsWith ρ G data (runSymmetrys G θ ss (XZextend G θ p) η) = outputsWith ρ G data η := by
  induction ss generalizing η with
  | nil => rfl
  | cons s ss ih =>
    have ha : outputsWith ρ G data (symmetryAction G θ s (XZextend G θ p s) η) =
        outputsWith ρ G data η := by
      rcases s with i | (i | i)
      · exact outputsWith_X ρ G data η i _
      · simp [XZextend,symmetryAction]
      · exact outputsWith_Z ρ G data η i.val _ ((mem_hiddenActive G θ i.val).mp i.property).1
    exact (ih _).trans ha

/-- The X/Z family preserves the evaluated model for any activation rho, including the stabilized log-softplus model. Log pairs may vanish. -/
theorem XZfamily_outputs {N : ℕ} (ρ : ℝ → ℝ) (G : Graph m n)
    (data : Fin N → Fin n → ℝ) (θ : Params m) (p : XZCoords G θ) :
    outputsWith ρ G data (XZfamily G θ p) = outputsWith ρ G data θ :=
  runSymmetrys_XZ_outputs ρ G data θ _ p θ

end EML
