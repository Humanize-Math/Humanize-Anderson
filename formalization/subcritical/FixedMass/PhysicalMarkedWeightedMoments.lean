import FixedMass.NonlinearUnboundedSpatialMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Weighted integration of real moments with a deterministic positive
envelope on the integrand. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem integral_abs_weighted_average_pow_le {Ω T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] (P : Measure Ω) (μ : Measure T)
    [IsProbabilityMeasure P] [IsFiniteMeasure μ]
    (F : Ω → T → ℝ) (hF : Measurable (uncurry F))
    (w : T → ℝ) (hw : Measurable w) (hw₀ : ∀ t, 0 < w t) (hWI : Integrable w μ)
    {B : ℝ} (hB : 0 ≤ B) {p : ℕ} (hp : 0 < p)
    (hMom : ∀ t, Integrable (fun ω => |F ω t|^p) P ∧
      (∫ ω,|F ω t|^p ∂P) ≤ (B*w t)^p) :
    Integrable (fun ω => |∫ t,F ω t ∂μ|^p) P ∧
      (∫ ω, |∫ t,F ω t ∂μ|^p ∂P) ≤ ((∫ t,w t ∂μ)*B)^p := by
  let ν := μ.withDensity (fun t => ENNReal.ofReal (w t))
  have hν : ν univ = ENNReal.ofReal (∫ t,w t ∂μ) := by
    rw [show ν = μ.withDensity (fun t => ENNReal.ofReal (w t)) from rfl,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hWI (.of_forall fun t => (hw₀ t).le)]
  letI : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.ofReal_lt_top⟩
  let G (ω : Ω) (t : T) := F ω t/w t
  have hGm : Measurable (uncurry G) := hF.div (hw.comp measurable_snd)
  have hGMom (t : T) : Integrable (fun ω => |G ω t|^p) P ∧ (∫ ω,|G ω t|^p ∂P) ≤ B^p := by
    have hEq (ω : Ω) : |G ω t|^p = (w t)⁻¹^p*|F ω t|^p := by
      dsimp only [G]
      rw [abs_div,abs_of_nonneg (hw₀ t).le,div_eq_mul_inv,mul_pow,mul_comm]
    refine ⟨((hMom t).1.const_mul ((w t)⁻¹^p)).congr (.of_forall fun ω => (hEq ω).symm),?_⟩
    simp_rw [hEq,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hMom t).2 (pow_nonneg (inv_nonneg.mpr (hw₀ t).le) _)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    field_simp [(hw₀ t).ne'] <;> ring
  have hEq (ω : Ω) : (∫ t,G ω t ∂ν) = ∫ t,F ω t ∂μ := by
    rw [show ν = μ.withDensity (fun t => ENNReal.ofReal (w t)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    change (ENNReal.ofReal (w t)).toReal • G ω t = F ω t
    rw [ENNReal.toReal_ofReal (hw₀ t).le,smul_eq_mul,show G ω t = F ω t/w t from rfl,mul_div_cancel₀ _ (hw₀ t).ne']
  have h := integral_abs_nonlinearWeightedSpatialAverage_pow_le_of_uniform_moments P ν G hGm hB hp hGMom
  have hν' : ν.real univ = ∫ t,w t ∂μ := by
    rw [Measure.real_def,hν,ENNReal.toReal_ofReal (integral_nonneg (fun t => (hw₀ t).le))]
  simpa only [hEq,hν'] using h

end FixedMass
