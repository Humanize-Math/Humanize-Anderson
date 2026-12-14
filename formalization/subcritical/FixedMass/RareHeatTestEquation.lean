import FixedMass.RareEuclideanHeatEquation
import FixedMass.RareHeatContinuity
import FixedMass.RareMollifiedWeakEquation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! On smooth compactly supported tests, the Euclidean heat density
intertwines the time derivative with the spatial Laplacian. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

theorem rareScaledHeatFn_hasDerivAt_test (k : RareWeakPDETest)
    {t : ℝ} (ht : 0 < t) (x : Coordinates 4) :
    HasDerivAt (fun s => rareScaledHeatFn s k.value x)
      (-rareScaledHeatFn t k.negativeLaplacian x) t := by
  let F (s : ℝ) (y : Coordinates 4) := euclideanHeat4 s (x-y)*k.value y
  let A (s : ℝ) (y : Coordinates 4) :=
    (squareSum (x-y)/(4*s^2)-2/s)*euclideanHeat4 s (x-y)
  let F' (s : ℝ) (y : Coordinates 4) := A s y*k.value y
  let S := Icc (t/2) (t+t/2) ×ˢ tsupport k.value
  have hAcont : ContinuousOn (fun p : ℝ × Coordinates 4 => A p.1 p.2) S := by
    have hS (p : ℝ × Coordinates 4) (hp : p ∈ S) : p.1 ≠ 0 :=
      ne_of_gt ((half_pos ht).trans_le hp.1.1)
    have hs : ContinuousOn (fun p : ℝ × Coordinates 4 => p.1) S := continuous_fst.continuousOn
    have hq : ContinuousOn (fun p : ℝ × Coordinates 4 => squareSum (x-p.2)) S :=
      (contDiff_rareSquareSum.continuous.comp (continuous_const.sub continuous_snd)).continuousOn
    have hπ : ContinuousOn (fun p : ℝ × Coordinates 4 => 4*Real.pi*p.1) S :=
      continuousOn_const.mul hs
    have hH : ContinuousOn (fun p : ℝ × Coordinates 4 => euclideanHeat4 p.1 (x-p.2)) S := by
      unfold euclideanHeat4
      exact ((hπ.pow 2).inv₀ (fun p hp => pow_ne_zero 2
        (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (hS p hp)))).mul
        (Real.continuous_exp.comp_continuousOn
          (hq.neg.div (continuousOn_const.mul hs) (fun p hp => mul_ne_zero (by norm_num) (hS p hp))))
    exact ((hq.div (continuousOn_const.mul (hs.pow 2))
      (fun p hp => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hS p hp)))).sub
      (continuousOn_const.div hs hS)).mul hH
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod k.compact).exists_bound_of_continuousOn hAcont
  have hB (s : ℝ) (hs : s ∈ ball t (t/2)) : s ∈ Ioo (t/2) (t+t/2) := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hs
    exact ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hCompact (s : ℝ) : HasCompactSupport (F s) := by
    exact k.compact.mul_left
  have hContinuous (s : ℝ) : Continuous (F s) :=
    ((contDiff_euclideanHeat4_space s).continuous.comp
      (continuous_const.sub continuous_id)).mul k.smooth.continuous
  have hDerivative (s : ℝ) (hs : s ∈ ball t (t/2)) (y : Coordinates 4) :
      HasDerivAt (fun z => F z y) (F' s y) s :=
    (euclideanHeat4_hasDerivAt_time ((half_pos ht).trans (hB s hs).1) (x-y)).mul_const (k.value y)
  have hMa : AEStronglyMeasurable (F' t) volume := by
    have hq : Continuous (fun y : Coordinates 4 => squareSum (x-y)) :=
      contDiff_rareSquareSum.continuous.comp (continuous_const.sub continuous_id)
    have hg : Continuous (fun y : Coordinates 4 => euclideanHeat4 t (x-y)) :=
      (contDiff_euclideanHeat4_space t).continuous.comp (continuous_const.sub continuous_id)
    exact (((hq.div_const _).sub continuous_const).mul hg |>.mul k.smooth.continuous).aestronglyMeasurable
  have hBound : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), ∀ s ∈ ball t (t/2),
      ‖F' s y‖ ≤ max C 0*‖k.value y‖ := .of_forall fun y s hs => by
    by_cases hy : y ∈ tsupport k.value
    · rw [show F' s y = A s y*k.value y from rfl,norm_mul]
      have h := hC (s,y) ⟨⟨(hB s hs).1.le,(hB s hs).2.le⟩,hy⟩
      exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (norm_nonneg _)
    · have h₀ : k.value y = 0 := by
        by_contra hn
        exact hy (subset_tsupport _ hn)
      simp [F',h₀]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := t) (F := F) (F' := F') (bound := fun y => max C 0*‖k.value y‖) (half_pos ht)
    (.of_forall fun s => (hContinuous s).aestronglyMeasurable)
    ((hContinuous t).integrable_of_hasCompactSupport (hCompact t)) hMa hBound
    ((k.smooth.continuous.integrable_of_hasCompactSupport k.compact).norm.const_mul (max C 0))
    (.of_forall fun y s hs => hDerivative s hs y)).2
  have hValue : (∫ y,F' t y) = -rareScaledHeatFn t k.negativeLaplacian x := by
    rw [← rareEuclideanHeat_integral_scaled ht]
    let g (y : Coordinates 4) := euclideanHeat4 t (x-y)
    have hg : ContDiff ℝ ∞ g := (contDiff_euclideanHeat4_space t).comp
      (contDiff_const.sub contDiff_id)
    rw [show (∫ y,euclideanHeat4 t (x-y)*k.negativeLaplacian y) =
        ∫ y,g y*k.negativeLaplacian y from rfl,integral_rareStrongNegLaplacian_mul_test_eq hg,
      ← integral_neg]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change A t y*k.value y = -(rareStrongNegLaplacian g y*k.value y)
    rw [show g = (fun y => euclideanHeat4 t (x-y)) from rfl,
      rareStrongNegLaplacian_reflect (contDiff_euclideanHeat4_space t)]
    change A t y*k.value y = -(rareStrongNegLaplacian (euclideanHeat4 t) (x-y)*k.value y)
    rw [rareStrongNegLaplacian_euclideanHeat4 ht]
    simp only [A,neg_mul,neg_neg]
  rw [hValue] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [show ∀ᶠ s in 𝓝 t, 0 < s from Ioi_mem_nhds ht] with s hs
  exact (rareEuclideanHeat_integral_scaled hs k.value x).symm

end FixedMass
