import FixedMass.RareKatoWeak
import PAM4D.GaussianSecondDifference

/-! The exact four-dimensional Euclidean heat density solves the heat
equation for the same spatial differential operator as the rare weak tests. -/

open ContinuousLinearMap Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

theorem contDiff_rareSquareSum : ContDiff ℝ ∞ (squareSum : Coordinates 4 → ℝ) := by
  unfold squareSum
  exact ContDiff.sum (fun i _ => (contDiff_apply ℝ ℝ i).pow 2)

theorem contDiff_euclideanHeat4_space (t : ℝ) : ContDiff ℝ ∞ (euclideanHeat4 t) := by
  unfold euclideanHeat4
  exact contDiff_const.mul (contDiff_rareSquareSum.neg.div_const _).exp

private theorem rareDirectionalDerivative_along_line
    {u : Coordinates 4 → ℝ} (hu : ContDiff ℝ ∞ u) (x d : Coordinates 4) (s : ℝ) :
    deriv (fun v : ℝ => u (x+v • d)) s = rareDirectionalDerivative d u (x+s • d) := by
  have hL : HasDerivAt (fun v : ℝ => x+v • d) d s := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id s).smul_const d).const_add x)
  exact (((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hL).deriv

private theorem euclideanHeat4_eq_profile (t : ℝ) (x : Coordinates 4) :
    euclideanHeat4 t x = ((4*Real.pi*t)^2)⁻¹ * gaussianProfile (1/(4*t)) x := by
  rw [euclideanHeat4,gaussianProfile]
  congr 2
  ring

theorem rareDirectionalSecond_euclideanHeat4
    (t : ℝ) (x d : Coordinates 4) :
    rareDirectionalDerivative d (rareDirectionalDerivative d (euclideanHeat4 t)) x =
      (4*(1/(4*t))^2*(heatDot x d)^2-2*(1/(4*t))*squareSum d) * euclideanHeat4 t x := by
  let c : ℝ := ((4*Real.pi*t)^2)⁻¹
  let a : ℝ := 1/(4*t)
  have h₀ (s : ℝ) := (gaussianProfile_line_hasDerivAt a x d s).const_mul c
  have h₁ (s : ℝ) :
      deriv (fun v : ℝ => euclideanHeat4 t (x+v • d)) s =
        c * deriv (fun v : ℝ => gaussianProfile a (x+v • d)) s := by
    simp only [euclideanHeat4_eq_profile,c,a]
    exact (h₀ s).deriv.trans (congrArg (fun z : ℝ => c*z) (gaussianProfile_line_hasDerivAt a x d s).deriv.symm)
  have h₂ : (fun s : ℝ => rareDirectionalDerivative d (euclideanHeat4 t) (x+s • d)) =
      fun s => c*deriv (fun v : ℝ => gaussianProfile a (x+v • d)) s := by
    funext s
    rw [← rareDirectionalDerivative_along_line (contDiff_euclideanHeat4_space t),h₁]
  have h := rareDirectionalDerivative_along_line
    (rareDirectionalDerivative_contDiff (contDiff_euclideanHeat4_space t) d) x d 0
  rw [zero_smul,add_zero,h₂] at h
  rw [← h,((gaussianProfile_line_second_hasDerivAt a x d 0).const_mul c).deriv,
    zero_smul,add_zero,euclideanHeat4_eq_profile]
  dsimp only [c,a]
  ring

theorem euclideanHeat4_hasDerivAt_time {t : ℝ} (ht : 0 < t) (x : Coordinates 4) :
    HasDerivAt (fun s : ℝ => euclideanHeat4 s x)
      ((squareSum x/(4*t^2)-2/t)*euclideanHeat4 t x) t := by
  have hLin : HasDerivAt (fun s : ℝ => 4*Real.pi*s) (4*Real.pi) t := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul (4*Real.pi)
  have hDen : 4*Real.pi*t ≠ 0 := ne_of_gt (by positivity)
  have hPref := (hLin.pow 2).inv (pow_ne_zero 2 hDen)
  have hDen' : 4*t ≠ 0 := ne_of_gt (by positivity)
  have hLin' : HasDerivAt (fun s : ℝ => 4*s) 4 t := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul 4
  have hExp := ((hasDerivAt_const t (-squareSum x)).div hLin' hDen').exp
  convert hPref.mul hExp using 1
  unfold euclideanHeat4
  push_cast
  field_simp [ht.ne',Real.pi_ne_zero]
  ring

theorem rareStrongNegLaplacian_euclideanHeat4 {t : ℝ} (ht : 0 < t) (x : Coordinates 4) :
    rareStrongNegLaplacian (euclideanHeat4 t) x =
      -((squareSum x/(4*t^2)-2/t)*euclideanHeat4 t x) := by
  have hDot (i : Fin 4) : heatDot x (Pi.single i (1 : ℝ)) = x i := by
    simp [heatDot,Pi.single_apply,Finset.mul_sum,mul_ite]
  have hSq (i : Fin 4) : squareSum (Pi.single i (1 : ℝ)) = 1 := by
    simp [squareSum,Pi.single_apply,ite_pow]
  simp only [rareStrongNegLaplacian,rareDirectionalSecond_euclideanHeat4,hDot,hSq,mul_one]
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [squareSum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 2
  field_simp [ht.ne']
  ring

end FixedMass
