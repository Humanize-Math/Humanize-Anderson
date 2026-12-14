import FixedMass.RareWeightedCauchy
import FixedMass.RareHeatContinuity

/-! The exact four-dimensional heat smoothing has the L² to L∞
scaling needed for integrability of the rare weak limit. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

theorem rareEuclideanHeatFn_norm_le_inverse_time {t : ℝ} (ht : 0 < t)
    (u : EuclideanRealL2) (x : Coordinates 4) :
    ‖rareEuclideanHeatFn t u x‖ ≤ ‖u‖/(4*Real.pi*t) := by
  let w (y : Coordinates 4) := euclideanHeat4 t (x-y)
  let d : ℝ := 4*Real.pi*t
  have hd : 0 < d := by dsimp [d]; positivity
  have hwM : Measurable w := (euclideanHeat4_measurable t).comp (measurable_const.sub measurable_id)
  have hw₀ (y : Coordinates 4) : 0 ≤ w y := euclideanHeat4_nonneg _ _
  have hPres : MeasurePreserving (fun y : Coordinates 4 => x-y) volume volume := by
    simpa only [Function.comp_def,sub_eq_add_neg,add_comm] using
      (measurePreserving_add_right (volume : Measure (Coordinates 4)) x).comp (Measure.measurePreserving_neg volume)
  have hw : Integrable w := (hPres.integrable_comp (euclideanHeat4_measurable t).aestronglyMeasurable).2
    (euclideanHeat4_integrable ht)
  have hMass : (∫ y,w y) = 1 :=
    (integral_sub_left_eq_self (euclideanHeat4 t) volume x).trans (euclideanHeat4_integral ht)
  have hB (y : Coordinates 4) : w y ≤ (d^2)⁻¹ := rareEuclideanHeat_bound ht.le (x-y)
  have hU₂ := rareEuclideanL2_integrable_sq u
  have hUW : Integrable (fun y => (u y)^2*w y) := by
    refine (hU₂.mul_const ((d^2)⁻¹)).mono' (hU₂.aestronglyMeasurable.mul hwM.aestronglyMeasurable)
      (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw₀ y))]
    exact mul_le_mul_of_nonneg_left (hB y) (sq_nonneg _)
  have hEnergy := rare_integral_weighted_sq_le (⇑u) w (Lp.memLp u).aestronglyMeasurable hw
    (.of_forall hw₀) hUW
  rw [hMass,one_mul] at hEnergy
  have hQ : (∫ y,(u y)^2*w y) ≤ ((‖u‖/d)^2) := by
    refine (integral_mono_ae hUW (hU₂.mul_const ((d^2)⁻¹))
      (.of_forall fun y => mul_le_mul_of_nonneg_left (hB y) (sq_nonneg _))).trans_eq ?_
    rw [integral_mul_const,rareL2_integral_sq,div_pow,div_eq_mul_inv]
  have hPair : rareEuclideanHeatFn t u x = ∫ y,u y*w y := by
    unfold rareEuclideanHeatFn
    exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
  have hSq : (‖rareEuclideanHeatFn t u x‖)^2 ≤ (‖u‖/d)^2 := by
    rw [hPair,Real.norm_eq_abs,sq_abs]
    exact hEnergy.trans hQ
  exact le_of_sq_le_sq hSq (div_nonneg (norm_nonneg _) hd.le)

theorem ae_rareEuclideanHeatAtTime_norm_le_inverse_time {t : ℝ} (ht : 0 < t)
    (u : EuclideanRealL2) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      ‖rareEuclideanHeatAtTime t u x‖ ≤ ‖u‖/(4*Real.pi*t) := by
  rw [rareEuclideanHeatAtTime,dif_pos ht]
  exact (rareEuclideanHeat_coe ht u).mono fun x hx => by
    rw [hx]
    exact rareEuclideanHeatFn_norm_le_inverse_time ht u x

end FixedMass
