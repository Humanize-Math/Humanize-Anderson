import Critical.AnnulusFreeTrial
import Mathlib.MeasureTheory.Integral.Prod

/-! Convex averaging over the common spatial offset. For the final
restriction to good tapes, the cancellation estimate is taken under
the full tape law before using monotonicity of the integral. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory
open scoped ENNReal NNReal
set_option maxHeartbeats 320000

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {B : ℝ} {Y : Γ → Ω → ℝ}

theorem power_formula (X : Ω → ℝ) :
    (eLpNorm X 128 μ)^(128:ℝ) = ∫⁻ z, ‖X z‖ₑ ^ (128:ℝ) ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (μ:=μ) (f:=X)
    (show (128:ℝ≥0) ≠ 0 by norm_num)

theorem average_bill [IsProbabilityMeasure ν] [SFinite μ]
    (hm : Measurable (Function.uncurry Y)) (hn : 0 ≤ B)
    (hy : ∀ t, eLpNorm (Y t) 128 μ ≤ ENNReal.ofReal B) :
    Bill μ (fun z => ∫ t, Y t z ∂ν) B := by
  refine ⟨hn,hm.stronglyMeasurable.integral_prod_left.measurable,?_⟩
  refine (ENNReal.rpow_le_rpow_iff (show (0:ℝ)<128 by norm_num)).mp ?_
  rw [power_formula]
  have hi (z : Ω) : Measurable (fun t => Y t z) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have he (z : Ω) : ‖∫ t, Y t z ∂ν‖ₑ ^ (128:ℝ) ≤
      ∫⁻ t, ‖Y t z‖ₑ ^ (128:ℝ) ∂ν := by
    rw [← power_formula (fun t => Y t z)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hi z).aestronglyMeasurable
  refine (lintegral_mono he).trans ?_
  have h : Measurable (Function.uncurry (fun t z => ‖Y t z‖ₑ ^ (128:ℝ))) :=
    hm.enorm.pow_const _
  rw [← lintegral_lintegral_swap (μ:=ν) (ν:=μ) h.aemeasurable]
  have ht (t : Γ) : (∫⁻ z, ‖Y t z‖ₑ ^ (128:ℝ) ∂μ) ≤
      (ENNReal.ofReal B)^(128:ℝ) := by
    rw [← power_formula (Y t)]
    exact ENNReal.rpow_le_rpow (hy t) (by norm_num)
  exact (lintegral_mono ht).trans_eq (by simp)

theorem Bill.compare {E : Type*} [NormedAddCommGroup E]
    {X : Ω → E} {F : Ω → ℝ} {s : Set Ω} {R : ℝ}
    (h : Bill μ F B)
    {D : Ω → ℝ} (hD : Bill (μ.restrict s) D R)
    (hc : ∀ᵐ z ∂μ.restrict s, ‖X z‖ ≤ |F z| + D z) :
    eLpNorm X 128 (μ.restrict s) ≤ ENNReal.ofReal (B+R) := by
  rw [ENNReal.ofReal_add h.nn hD.nn]
  have hm := h.meas.norm.aestronglyMeasurable (μ:=μ.restrict s)
  have hb : eLpNorm (fun z => ‖F z‖) 128 (μ.restrict s) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_norm]
    exact (eLpNorm_mono_measure F Measure.restrict_le_self).trans h.bound
  refine le_trans (eLpNorm_mono_ae ?_) ((eLpNorm_add_le hm hD.meas.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans (add_le_add hb hD.bound))
  filter_upwards [hc] with z hz
  simp only [Pi.add_apply,Real.norm_eq_abs]
  exact hz.trans (le_abs_self _)

end Critical.Tangent.FreeSum
