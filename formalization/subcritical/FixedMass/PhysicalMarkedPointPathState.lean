import FixedMass.PhysicalMarkedPointInterval
import FixedMass.PhysicalScreeningEmptySchedule

/-! The common marked path uses one fixed observation heat time and
the physical logarithmic cutoff at each state. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalNormalizedMarkedPointState {Ω : Type*} [MeasurableSpace Ω] {m r₀ θ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (U : ScreeningPotentialSection Ω)
    (R : ℝ) (x y : UnitTorus) (v : ℝ) (ω : Ω) : ℝ :=
  R^4*(physicalHeatSmoothedKernel hθ (effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator ω)) (x,y)).re

theorem physicalNormalizedMarkedPointState_eq_at_logRadius {Ω : Type*} [MeasurableSpace Ω] {m r₀ θ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (U : ScreeningPotentialSection Ω)
    (R : ℝ) (x y : UnitTorus) (v : ℝ) (ω : Ω) :
    let ρ := r₀*Real.exp v
    let hρ := mul_pos hr₀ (Real.exp_pos v)
    physicalNormalizedMarkedPointState hm hr₀ hθ U R x y v ω = R^4*
      (physicalHeatSmoothedKernel hθ (effectiveMarked (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)) (x,y)).re := by
  intro ρ hρ
  unfold physicalNormalizedMarkedPointState cutoffGreenLog
  rw [cutoffTime_eq_logRadius_sq,cutoffGreenPath_of_pos hm (sq_pos_of_pos hρ)]

theorem measurable_physicalNormalizedMarkedPointState {Ω : Type*} [MeasurableSpace Ω] {m r₀ θ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (U : ScreeningPotentialSection Ω)
    (R : ℝ) (x y : UnitTorus) (v : ℝ) :
    Measurable (physicalNormalizedMarkedPointState hm hr₀ hθ U R x y v) := by
  let ρ := r₀*Real.exp v
  have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos _)
  let J (ω : Ω) := effectiveMarked (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
  have hJ (f : UnitTorusL2) : Measurable (fun ω => J ω f) :=
    (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).snd.fst
  have hF := (Complex.continuous_re.measurable.comp
    (measurable_kernelPair (A := J) hJ (physicalHeatVector hθ x) (physicalHeatVector hθ y))).const_mul (R^4)
  have hEq : physicalNormalizedMarkedPointState hm hr₀ hθ U R x y v = fun ω =>
      R^4*(physicalHeatSmoothedKernel hθ (J ω) (x,y)).re :=
    funext (physicalNormalizedMarkedPointState_eq_at_logRadius hm hr₀ hθ U R x y v)
  rwa [hEq]

set_option maxHeartbeats 1300000 in
theorem integrable_physicalNormalizedMarkedPointState_of_gap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m r₀ θ δ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) (R : ℝ) (x y : UnitTorus) (v : ℝ)
    (hGap : ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ (U.operator ω)) :
    Integrable (physicalNormalizedMarkedPointState hm hr₀ hθ U R x y v) μ := by
  let ρ := r₀*Real.exp v
  have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos _)
  obtain ⟨C,hC,hKernel⟩ := exists_norm_physicalHeatSmoothedKernel_le hθ
  let q := δ/ρ^2
  have hq : 0 < q := div_pos hδ (sq_pos_of_pos hρ)
  let B := R^4*C*(1+U.bound*q⁻¹)^2
  refine (integrable_const B).mono'
    (measurable_physicalNormalizedMarkedPointState hm hr₀ hθ U R x y v).aestronglyMeasurable ?_
  filter_upwards [hGap] with ω hw
  let J := effectiveMarked (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
  have hN : ‖J‖ ≤ (1+‖U.operator ω‖*q⁻¹)^2 :=
    (effective_fields_norm_le hm (pow_pos hρ 2) hq (U.operator ω) (U.operator_inner_symmetric ω) hw).2
  have hNorm : ‖J‖ ≤ (1+U.bound*q⁻¹)^2 := hN.trans (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_right (U.operator_norm_le ω) (inv_nonneg.mpr hq.le)) _) 2)
  rw [physicalNormalizedMarkedPointState_eq_at_logRadius]
  change ‖R^4*(physicalHeatSmoothedKernel hθ J (x,y)).re‖ ≤ B
  have hR : 0 ≤ R^4 := by positivity
  rw [norm_mul,Real.norm_of_nonneg hR,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((hKernel J (x,y)).trans (mul_le_mul_of_nonneg_left hNorm hC))) hR).trans_eq (by dsimp only [B]; ring)

theorem eLpNorm_centeredKernelStatistic_comp_measurePreserving
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) (F : Ξ → ℝ) (hF : Measurable F) (p : ℕ) :
    eLpNorm (centeredKernelStatistic μ (F ∘ f)) p μ = eLpNorm (centeredKernelStatistic ν F) p ν := by
  have hEq : centeredKernelStatistic μ (F ∘ f) = centeredKernelStatistic ν F ∘ f :=
    funext (centeredKernelStatistic_comp_measurePreserving hf F hF)
  have hC : AEStronglyMeasurable (centeredKernelStatistic ν F) ν := (hF.sub_const _).aestronglyMeasurable
  rw [hEq]
  exact eLpNorm_comp_measurePreserving hC hf

end FixedMass
