import PaperAlignment.EllipsePolarPair
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Conditional on the sum of the two squared radii, the fraction
of that sum in the first plane is uniform. -/
noncomputable section
namespace Critical.Shape.Ellipse
open MeasureTheory Set PAM4D
open scoped ENNReal
set_option maxHeartbeats 550000
local notation "X" => PAM4D.Coordinates 4
local notation "Y" => PAM4D.Coordinates 2

def angularTest (g F : ℝ → ℝ) (p : ℝ × ℝ) := g p.1 * F (p.2 / p.1)

theorem slice_formula (g F : ℝ → ℝ) (s : ℝ) :
    (∫ t, wedge.indicator (angularTest g F) (s,t)) =
    (Ioi (0 : ℝ)).indicator (fun u => g u * u) s * ∫ t in (0:ℝ)..1, F t := by
  have he : (fun t => wedge.indicator (angularTest g F) (s,t)) =
      (Ioo 0 s).indicator (fun t => g s * F (t / s)) := by
    funext t
    by_cases h : 0 < t ∧ t < s <;> simp [wedge,angularTest,Set.indicator,h]
  rw [he, integral_indicator measurableSet_Ioo]
  by_cases hs : 0 < s
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div F hs.ne',
        Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs),zero_div,div_self hs.ne',smul_eq_mul,mul_assoc]
  simp [Ioo_eq_empty hs,hs]

theorem wedge_formula (g F : ℝ → ℝ)
    (hi : IntegrableOn (angularTest g F) wedge) :
    (∫ p in wedge, angularTest g F p) =
      (∫ s in Ioi (0 : ℝ), g s*s) * ∫ t in (0:ℝ)..1, F t := by
  have hi' := (integrable_indicator_iff measurable_wedge).2 hi
  rw [← integral_indicator measurable_wedge,Measure.volume_eq_prod ℝ ℝ, integral_prod _ hi']
  simp_rw [slice_formula]
  rw [integral_mul_const, integral_indicator measurableSet_Ioi]

theorem radial_formula (g F : ℝ → ℝ) (hg : Continuous g) (hF : Continuous F)
    (hi : Integrable fun x => g (square x) * F (fraction x)) :
    (∫ x, g (square x) * F (fraction x)) =
      ((area*area).toReal * ∫ s in Ioi (0 : ℝ), g s*s) * ∫ t in (0:ℝ)..1, F t := by
  let μ := (area*area) • volume.restrict wedge
  have hm : Measurable (angularTest g F) :=
    (hg.measurable.comp measurable_fst).mul
      (hF.measurable.comp (measurable_snd.div measurable_fst))
  have hiμ : Integrable (angularTest g F) μ := by
    unfold μ
    rw [← measure_wedge.map_eq]
    exact (integrable_map_measure hm.aestronglyMeasurable measure_wedge.measurable.aemeasurable).2 hi
  have hi' : IntegrableOn (angularTest g F) wedge :=
    (integrable_smul_measure (mul_ne_zero area_nonzero area_nonzero)
      (ENNReal.mul_ne_top area_finite area_finite)).1 hiμ
  change (∫ x, angularTest g F (splitRadius x)) = _
  rw [← integral_map measure_wedge.measurable.aemeasurable hm.aestronglyMeasurable,
    measure_wedge.map_eq, integral_smul_measure, wedge_formula g F hi',smul_eq_mul,mul_assoc]

end Critical.Shape.Ellipse
end
