import EML.Actions

set_option maxHeartbeats 800000

namespace EML

theorem contDiff_parameterCoordinate {m : ℕ} {k : WithTop ℕ∞} (j : Fin m) (r : Fin 6) :
    ContDiff ℝ k (fun p : Params m × ℝ => p.1 j r) :=
  (contDiff_apply_apply ℝ ℝ j r).comp contDiff_fst

theorem contDiff_X {m : ℕ} {k : WithTop ℕ∞} (i : Fin m) :
    ContDiff ℝ k (fun p : Params m × ℝ => X p.1 i p.2) := by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro r
  dsimp only [X]
  split_ifs
  · exact contDiff_snd.neg.exp.mul (contDiff_parameterCoordinate j a)
  · exact (contDiff_parameterCoordinate j c).add contDiff_snd
  · exact contDiff_parameterCoordinate j r

theorem contDiff_Y {m n : ℕ} {k : WithTop ℕ∞} (G : Graph m n) (i : Fin m) :
    ContDiff ℝ k (fun p : Params m × ℝ => Y G p.1 i p.2) := by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro r
  dsimp only [Y]
  split_ifs
  · exact (contDiff_parameterCoordinate j c).sub
      (((contDiff_parameterCoordinate j b).mul (contDiff_parameterCoordinate i d)).mul contDiff_snd)
  · exact (contDiff_parameterCoordinate j c).sub contDiff_const
  · exact contDiff_snd.exp.mul (contDiff_parameterCoordinate j e)
  · exact contDiff_parameterCoordinate j e
  · exact (contDiff_snd.exp.mul (contDiff_parameterCoordinate j f)).sub
      (((contDiff_parameterCoordinate j e).mul (contDiff_parameterCoordinate i d)).mul contDiff_snd)
  · exact (contDiff_snd.exp.mul (contDiff_parameterCoordinate j f)).sub contDiff_const
  · exact (contDiff_parameterCoordinate j f).sub
      (((contDiff_parameterCoordinate j e).mul (contDiff_parameterCoordinate i d)).mul contDiff_snd)
  · exact (contDiff_parameterCoordinate j f).sub contDiff_const
  · exact contDiff_parameterCoordinate j r

theorem contDiff_Z {m n : ℕ} {k : WithTop ℕ∞} (G : Graph m n) (i : Fin m) :
    ContDiff ℝ k (fun p : Params m × ℝ => Z G p.1 i p.2) := by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro r
  dsimp only [Z, Zscale]
  split_ifs
  · exact contDiff_snd.exp.mul (contDiff_parameterCoordinate j r)
  · exact contDiff_parameterCoordinate j r
  · exact (contDiff_parameterCoordinate j b).div contDiff_snd.exp (fun _ => Real.exp_ne_zero _)
  · exact contDiff_parameterCoordinate j b
  · exact (contDiff_parameterCoordinate j e).div contDiff_snd.exp (fun _ => Real.exp_ne_zero _)
  · exact contDiff_parameterCoordinate j e
  · exact contDiff_parameterCoordinate j r

theorem contDiff_X_fixed {m : ℕ} {k : WithTop ℕ∞} (i : Fin m) (t : ℝ) :
    ContDiff ℝ k (fun θ : Params m => X θ i t) := by
  have hp : ContDiff ℝ k (fun θ : Params m => (θ,t)) := contDiff_id.prod contDiff_const
  have H := (contDiff_X (k := k) i).comp hp
  simpa only [Function.comp_def] using H

theorem contDiff_Y_fixed {m n : ℕ} {k : WithTop ℕ∞} (G : Graph m n)
    (i : Fin m) (t : ℝ) : ContDiff ℝ k (fun θ : Params m => Y G θ i t) := by
  have hp : ContDiff ℝ k (fun θ : Params m => (θ,t)) := contDiff_id.prod contDiff_const
  have H := (contDiff_Y (k := k) G i).comp hp
  simpa only [Function.comp_def] using H

theorem contDiff_Z_fixed {m n : ℕ} {k : WithTop ℕ∞} (G : Graph m n)
    (i : Fin m) (t : ℝ) : ContDiff ℝ k (fun θ : Params m => Z G θ i t) := by
  have hp : ContDiff ℝ k (fun θ : Params m => (θ,t)) := contDiff_id.prod contDiff_const
  have H := (contDiff_Z (k := k) G i).comp hp
  simpa only [Function.comp_def] using H

end EML
