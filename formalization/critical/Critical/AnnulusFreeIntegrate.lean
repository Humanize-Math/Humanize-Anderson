import Critical.AnnulusFreeOffset
import Mathlib.MeasureTheory.Integral.Prod

/-! Moment controls commute with averaging under an almost everywhere
bound on the sections. Only the joint norm needs to be measurable. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory
open scoped ENNReal NNReal
set_option maxHeartbeats 320000

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {B : ℝ} {Y : Γ → Ω → ℝ}

private theorem average_bound [IsProbabilityMeasure ν] [SFinite μ]
    (hm : Measurable (Function.uncurry Y)) (hy : ∀ᵐ t ∂ν, eLpNorm (Y t) 128 μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun z => ∫ t, Y t z ∂ν) 128 μ ≤ ENNReal.ofReal B := by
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
  have ht : ∀ᵐ t ∂ν, (∫⁻ z, ‖Y t z‖ₑ ^ (128:ℝ) ∂μ) ≤
      (ENNReal.ofReal B)^(128:ℝ) := by
    filter_upwards [hy] with t ht
    rw [← power_formula (Y t)]
    exact ENNReal.rpow_le_rpow ht (by norm_num)
  exact (lintegral_mono_ae ht).trans_eq (by simp)

theorem average_price [IsProbabilityMeasure ν] [SFinite μ]
    {F : Γ → Ω → ℂ} {X : Ω → ℂ}
    (hm : AEMeasurable (fun p : Γ × Ω => ‖F p.1 p.2‖) (ν.prod μ))
    (hx : ∀ᵐ z ∂μ, X z = ∫ t, F t z ∂ν)
    (hy : ∀ᵐ t ∂ν, eLpNorm (F t) 128 μ ≤ ENNReal.ofReal B) :
    eLpNorm X 128 μ ≤ ENNReal.ofReal B := by
  let G := fun p : Γ × Ω => ‖F p.1 p.2‖
  let f := hm.mk G
  have hu : ∀ᵐ p ∂ν.prod μ, ‖F p.1 p.2‖ = f p := hm.ae_eq_mk
  have ha := Measure.ae_ae_of_ae_prod hu
  have hb : ∀ᵐ z ∂μ, ∀ᵐ t ∂ν, ‖F t z‖ = f (t,z) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hu)
  have hc : ∀ᵐ t ∂ν, eLpNorm (fun z => f (t,z)) 128 μ ≤ ENNReal.ofReal B := by
    filter_upwards [ha,hy] with t ht hw
    rw [← eLpNorm_congr_ae (show (fun z => ‖F t z‖) =ᵐ[μ] fun z => f (t,z) from ht),
      eLpNorm_norm]
    exact hw
  refine le_trans (eLpNorm_mono_ae ?_) (average_bound (Y:=Function.curry f)
    hm.measurable_mk hc)
  filter_upwards [hb,hx] with z hz he
  rw [he, Real.norm_eq_abs]
  exact ((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae hz)).trans
    (le_abs_self _)

end Critical.Tangent.FreeSum
