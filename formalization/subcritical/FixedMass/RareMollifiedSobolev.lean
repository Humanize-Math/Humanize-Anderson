import FixedMass.RareWeightedCauchy
import FixedMass.RareMollifiedWeakEquation

/-! The first and second directional derivatives of the smooth
mollification of an L² function are again in L². -/

open ContinuousLinearMap Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators Convolution ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

theorem memLp_rareMollify_two_of_continuous_compact {φ u : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hu : MemLp u 2 volume) :
    MemLp (rareMollify φ u) 2 volume := by
  have hULoc : LocallyIntegrable u volume := hu.locallyIntegrable (by norm_num)
  have hw : Integrable (fun y => |φ y|) := (hφ.integrable_of_hasCompactSupport hc).abs
  have hu₂ : Integrable (fun y => (u y)^2) := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  let A (x : Coordinates 4) := rareMollify (fun y => |φ y|) (fun y => (u y)^2) x
  have hA : Integrable A := by
    change Integrable (rareMollify (fun y => |φ y|) (fun y => (u y)^2))
    rw [rareMollify_eq_convolution]
    exact hu₂.integrable_convolution (lsmul ℝ ℝ) hw
  have hCont : Continuous (rareMollify φ u) := by
    rw [rareMollify_eq_convolution]
    exact hc.continuous_convolution_right (lsmul ℝ ℝ) hULoc hφ
  apply (memLp_two_iff_integrable_sq hCont.aestronglyMeasurable).2
  refine (hA.const_mul (∫ y,|φ y|)).mono' (hCont.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
  let w (y : Coordinates 4) := |φ (x-y)|
  have hw₁ : Integrable w := by
    have h := integral_rareMollify_integrable hφ.abs hc.abs (locallyIntegrable_const (1 : ℝ)) x
    simpa only [one_mul,w] using h
  have hwU : Integrable (fun y => |u y|^2*w y) := by
    simpa only [sq_abs] using integral_rareMollify_integrable hφ.abs hc.abs hu₂.locallyIntegrable x
  have h := rare_integral_weighted_sq_le (fun y => |u y|) w
    (continuous_abs.comp_aestronglyMeasurable hu.aestronglyMeasurable) hw₁
    (.of_forall fun _ => abs_nonneg _) hwU
  have hEq : (∫ y,w y) = ∫ y,|φ y| := integral_sub_left_eq_self (fun y => |φ y|) volume x
  rw [hEq] at h
  simp only [sq_abs] at h
  have hNorm : |rareMollify φ u x| ≤ ∫ y,|u y| * w y := by
    refine (norm_integral_le_integral_norm (fun y => u y * φ (x-y))).trans_eq ?_
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change ‖u y*φ (x-y)‖ = |u y| * |φ (x-y)|
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  change ‖(rareMollify φ u x)^2‖ ≤ (∫ y,|φ y|)*A x
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (rareMollify φ u x)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hNorm 2).trans h

theorem memLp_rareDirectionalDerivative_rareMollify_two {φ u : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : MemLp u 2 volume) (d : Coordinates 4) :
    MemLp (rareDirectionalDerivative d (rareMollify φ u)) 2 volume := by
  rw [rareDirectionalDerivative_rareMollify hφ hc (hu.locallyIntegrable (by norm_num))]
  exact memLp_rareMollify_two_of_continuous_compact (rareDirectionalDerivative_contDiff hφ d).continuous
    (hc.fderiv_apply (𝕜 := ℝ) d) hu

theorem memLp_rareDirectionalSecond_rareMollify_two {φ u : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : MemLp u 2 volume) (d : Coordinates 4) :
    MemLp (rareDirectionalDerivative d (rareDirectionalDerivative d (rareMollify φ u))) 2 volume := by
  rw [rareDirectionalDerivative_rareMollify hφ hc (hu.locallyIntegrable (by norm_num))]
  exact memLp_rareDirectionalDerivative_rareMollify_two (rareDirectionalDerivative_contDiff hφ d)
    (hc.fderiv_apply (𝕜 := ℝ) d) hu d

end FixedMass
