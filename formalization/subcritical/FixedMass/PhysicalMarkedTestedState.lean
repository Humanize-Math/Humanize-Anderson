import FixedMass.PhysicalMarkedTestedFlow
import FixedMass.PhysicalMarkedProjectedProbeData

/-! The fixed mixed-heat test of a reached marked state is integrable
on its actual Gaussian–Poisson prefix law. -/

open Filter Function MeasureTheory PAM4D
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalMarkedTestedStateUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem integrable_physicalMarkedTestedState_of_gap
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]
    {m δ r₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (v : ℝ) (U : ScreeningPotentialSection Ω)
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hGap : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ (U.operator p)) :
    Integrable (fun p => physicalMixedHeatTensorFunctional a f k s t hs ht
      (effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator p))) μ := by
  let r := r₀*Real.exp v
  let hr := mul_pos hr₀ (Real.exp_pos v)
  let hτ := pow_pos hr 2
  let K := cutoffGreen m (r^2) hm hτ
  let F := physicalMixedHeatTensorFunctional a f k s t hs ht
  let J (p : Ω) := effectiveMarked K (U.operator p)
  change Integrable (fun p => F (effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator p))) μ
  rw [cutoffGreenLog_eq_of_radius hm hr₀ hr rfl]
  have hJF : Measurable (fun p => F (J p)) :=
    measurable_physicalMixedHeatTensor_of_measurable_apply J (fun x =>
      (U.measurable_effectiveAction m (r^2) hm hτ x).snd.fst) a f k s t hs ht
  let c := (δ/r^2)⁻¹
  let C := (1+c*U.bound)^2
  have hc : 0 ≤ c := inv_nonneg.mpr (div_nonneg hδ.le hτ.le)
  have hC : 0 ≤ 1+c*U.bound := add_nonneg zero_le_one (mul_nonneg hc U.bound_nonneg)
  have hOne : ‖(1 : UnitTorusOperator)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by intro x; simp)
  refine (integrable_const (‖F‖*C)).mono' hJF.aestronglyMeasurable ?_
  filter_upwards [hGap] with p hp
  have hUnit : IsUnit (1-U.operator p*K) := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ)
    (U.operator p) (U.operator_inner_symmetric p) hp
  let R := screenedInverse m (r^2) hm hτ (U.operator p)
  have hR : ‖R‖ ≤ c := (screenedInverse_of_positive_gap hm hτ (div_pos hδ hτ)
    (U.operator p) (U.operator_inner_symmetric p) hp).2
  have hL : ‖1+U.operator p*R‖ ≤ 1+c*U.bound := (norm_add_le _ _).trans
    (add_le_add hOne (((norm_mul_le _ _).trans
      (mul_le_mul (U.operator_norm_le p) hR (norm_nonneg _) U.bound_nonneg)).trans_eq (mul_comm _ _)))
  have hRight : ‖1+R*U.operator p‖ ≤ 1+c*U.bound := (norm_add_le _ _).trans
    (add_le_add hOne ((norm_mul_le _ _).trans (mul_le_mul hR (U.operator_norm_le p) (norm_nonneg _) hc)))
  have hJ : ‖J p‖ ≤ C := by
    dsimp only [J,K]
    rw [(effective_fields_eq_of_screenedInverse hm hτ hUnit).2]
    exact ((norm_mul_le _ _).trans (mul_le_mul hL hRight (norm_nonneg _) hC)).trans_eq
      ((pow_two (1+c*U.bound)).symm)
  exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg _))

end FixedMass
