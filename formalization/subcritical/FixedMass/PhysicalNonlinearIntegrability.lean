import FixedMass.PhysicalNonlinearPrefixTails
import FixedMass.PhysicalKernelCellPairing

/-! Integrability of the literal scalar path tests follows directly
from the actual spectral gap and the bounded screened multiplication.
This allows all deterministic terms to be subtracted under expectation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem measurable_physicalMixedHeatTensorFunctional_apply_family
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (A : Ω → UnitTorusOperator)
    (hA : ∀ f, Measurable (fun p ↦ A p f))
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    Measurable (fun p ↦ physicalMixedHeatTensorFunctional c f k s t hs ht (A p)) := by
  simp_rw [physicalMixedHeatTensorFunctional_apply]
  apply Finset.measurable_sum
  intro i _
  let u := torusFourierHeat (s i) (hs i) (unitCoarseTestL2 (f i))
  let v := torusFourierHeat (t i) (ht i) (unitCoarseTestL2 (k i))
  have h : Measurable (fun p ↦ ⟪u,A p v⟫_ℂ) := (innerSL ℂ u).measurable.comp (hA v)
  exact (Complex.continuous_re.measurable.comp h).const_mul (c i)

set_option maxHeartbeats 850000 in
theorem integrable_physicalMixedHeatTensorFunctional_effectivePotential_of_gap
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m ρ δ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω)
    (hGap : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p))
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    let V (p : Ω) := effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator p)
    Integrable (fun p ↦ physicalMixedHeatTensorFunctional c f k s t hs ht (V p)) μ := by
  intro V
  let F := physicalMixedHeatTensorFunctional c f k s t hs ht
  let M := U.bound*ρ^2
  have hM : 0 ≤ M := mul_nonneg U.bound_nonneg (sq_nonneg _)
  have hBound : U.bound ≤ M/ρ^2 := by dsimp only [M]; rw [mul_div_cancel_right₀ _ (sq_pos_of_pos hρ).ne']
  have hVm (u : UnitTorusL2) : Measurable (fun p ↦ V p u) :=
    (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) u).fst
  apply (integrable_const (‖F‖*((M+M^2/δ)/ρ^2))).mono'
  · exact (measurable_physicalMixedHeatTensorFunctional_apply_family V hVm c f k s t hs ht).aestronglyMeasurable
  · filter_upwards [hGap] with p hp
    exact (F.le_opNorm (V p)).trans (mul_le_mul_of_nonneg_left
      (effectivePotential_norm_le_of_scaled_gap hm hρ hδ hM U p hBound hp) (norm_nonneg _))

set_option maxHeartbeats 850000 in
theorem integrable_physicalMixedHeatTensorFunctional_ordinaryEffectivePath_of_gap
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m r₀ δ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) (v : ℝ)
    (hGap : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ (U.operator p))
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    Integrable (fun p ↦ physicalMixedHeatTensorFunctional c f k s t hs ht (ordinaryEffectivePath hm r₀ U.operator v p)) μ := by
  rw [ordinaryEffectivePath_eq_at_logRadius hm hr₀ U.operator v]
  exact integrable_physicalMixedHeatTensorFunctional_effectivePotential_of_gap hm
    (mul_pos hr₀ (Real.exp_pos v)) hδ U hGap c f k s t hs ht

set_option maxHeartbeats 1300000 in
theorem integrable_physicalFrozenNonlinearIntervalTensorTest_of_gap
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m r₀ δ α a b : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1/2)
    (hab : a ≤ b) (U : ScreeningPotentialSection Ω)
    (hGap : ∀ᵐ p ∂μ, ∀ v ∈ Icc a b, physicalScreeningGapAt m hm
      (mul_pos hr₀ (Real.exp_pos v)) δ (U.operator p))
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*cutoffTime r₀ b ≤ s i) (ht : ∀ i, α*cutoffTime r₀ b ≤ t i) :
    Integrable (physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα U a b c f k s t) μ := by
  let hθ : 0 < α*cutoffTime r₀ b := mul_pos hα (cutoffTime_pos hr₀ b)
  let F := physicalMixedHeatTensorFunctional c f k s t (fun i ↦ hθ.le.trans (hs i)) (fun i ↦ hθ.le.trans (ht i))
  have hInt (v : ℝ) (hv : v ∈ Icc a b) :
      Integrable (fun p ↦ F (ordinaryEffectivePath hm r₀ U.operator v p)) μ :=
    integrable_physicalMixedHeatTensorFunctional_ordinaryEffectivePath_of_gap hm hr₀ hδ U v
      (hGap.mono (fun _ hp ↦ hp v hv)) c f k s t _ _
  apply ((hInt b ⟨hab,le_rfl⟩).sub (hInt a ⟨le_rfl,hab⟩)).congr
  filter_upwards [hGap] with p hp
  exact (physicalFrozenNonlinearPairing_residualTensor_interval_eq_sub hm hr₀ hα hα' hab U p
    (fun v hv ↦ physicalScreeningGapAt_isUnit_cutoffGreenLog hm hδ hr₀ U p v (hp v hv)) c f k s t hs ht).symm

end FixedMass
