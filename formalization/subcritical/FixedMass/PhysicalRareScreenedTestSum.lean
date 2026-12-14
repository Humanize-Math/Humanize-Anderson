import FixedMass.PhysicalNonlinearIntegrability
import FixedMass.PhysicalCoarsePrefixMGF

/-! Finite sums and exponential integrability for the physical linear
tests on one screened potential. Bounds use the actual gap. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance physicalRareScreenedTestSumUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalRareScreenedTensorPair (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (f k : C(UnitTorus, ℝ)) (V : UnitTorusOperator) : ℝ :=
  (⟪torusFourierHeat s hs (unitCoarseTestL2 f),V (torusFourierHeat t ht (unitCoarseTestL2 k))⟫_ℂ).re

theorem centered_physicalRareScreenedTensorPair_sum
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    (V : Ω → UnitTorusOperator) (a : I → ℝ)
    (s t : I → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) (f k : I → C(UnitTorus, ℝ))
    (hI : ∀ i, Integrable (physicalRareScreenedTensorPair (s i) (t i) (hs i) (ht i) (f i) (k i) ∘ V) μ)
    (ω : Ω) :
    centeredKernelStatistic μ (physicalMixedHeatTensorFunctional a f k s t hs ht ∘ V) ω =
      ∑ i,a i*centeredKernelStatistic μ
        (physicalRareScreenedTensorPair (s i) (t i) (hs i) (ht i) (f i) (k i) ∘ V) ω := by
  have hEq : physicalMixedHeatTensorFunctional a f k s t hs ht ∘ V =
      fun z ↦ ∑ i,a i*physicalRareScreenedTensorPair (s i) (t i) (hs i) (ht i) (f i) (k i) (V z) := by
    funext z
    exact physicalMixedHeatTensorFunctional_apply a f k s t hs ht (V z)
  rw [hEq]
  exact centeredKernelStatistic_weighted_finset_sum (s := Finset.univ) a
    (fun i ↦ physicalRareScreenedTensorPair (s i) (t i) (hs i) (ht i) (f i) (k i) ∘ V)
    (fun i _ ↦ hI i) ω

set_option maxHeartbeats 1500000 in
theorem integrable_exp_centered_physicalMixedTensor_of_gap
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m ρ δ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω)
    (hGap : ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator ω))
    (d : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (θ : ℝ) :
    let F := physicalMixedHeatTensorFunctional d f k s t hs ht
    let V := effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) ∘ U.operator
    Integrable (fun ω ↦ Real.exp (θ*centeredKernelStatistic μ (F ∘ V) ω)) μ := by
  intro F V
  let M := U.bound+U.bound^2*(δ/ρ^2)⁻¹
  have hV : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ M := by
    filter_upwards [hGap] with ω hω
    have h := (effective_fields_norm_le hm (pow_pos hρ 2) (div_pos hδ (sq_pos_of_pos hρ))
      (U.operator ω) (U.operator_inner_symmetric ω) hω).1
    exact h.trans (add_le_add (U.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) _) (by positivity)))
  have hVmeas (w : UnitTorusL2) : Measurable (fun ω ↦ V ω w) :=
    (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) w).fst
  have hF : Measurable (F ∘ V) :=
    measurable_physicalMixedHeatTensorFunctional_apply_family V hVmeas d f k s t hs ht
  let A := ‖F‖*M+‖∫ ω,(F ∘ V) ω ∂μ‖
  have hZ : ∀ᵐ ω ∂μ, ‖centeredKernelStatistic μ (F ∘ V) ω‖ ≤ A := by
    filter_upwards [hV] with ω hω
    exact (norm_sub_le _ _).trans (add_le_add_right
      ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))) _)
  refine (integrable_const (Real.exp (‖θ‖*A))).mono'
    (Real.continuous_exp.measurable.comp ((hF.sub_const _).const_mul θ)).aestronglyMeasurable ?_
  filter_upwards [hZ] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  exact (le_abs_self _).trans ((by rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs] :
    |θ*centeredKernelStatistic μ (F ∘ V) ω| = ‖θ‖*‖centeredKernelStatistic μ (F ∘ V) ω‖).trans_le
      (mul_le_mul_of_nonneg_left hω (norm_nonneg _)))

end FixedMass
