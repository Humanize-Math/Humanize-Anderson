import FixedMass.PhysicalKernelCellPairing
import FixedMass.RegionalProductAverage
import FixedMass.EffectiveScreeningLaw

/-! Conditional averaging of actual smoothed effective-potential cell
integrals for the §5.1 localization. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContinuousMap FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem physicalEffectiveKernelCellPairing_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {t m τ : ℝ} (ht : 0 < t) (hm : 0 < m) (hτ : 0 < τ)
    (U : ScreeningPotentialSection Ω)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) {S : Set UnitTorus} (hS : MeasurableSet S)
    {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hBound : ∀ᵐ p ∂P, ‖effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)‖ ≤ K) :
    Integrable (physicalKernelCellPairing ht
      (fun p ↦ effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)) ψ S R) P := by
  let V (p : Ω) := effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)
  have hV (f : UnitTorusL2) : Measurable (fun p ↦ V p f) :=
    (U.measurable_effectiveAction m τ hm hτ f).fst
  have hF := measurable_physicalKernelCellPairing ht V hV ψ S R
  obtain ⟨M,hM⟩ := (isCompact_range (continuous_physicalHeatVector (L := 1) ht).norm).bddAbove
  have hHeat (z : UnitTorus) : ‖physicalHeatVector ht z‖ ≤ M := hM (mem_range_self z)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hHeat 0)
  exact (integrable_const _).mono' hF.aestronglyMeasurable (hBound.mono fun p hp ↦ by
    simpa only [Real.norm_eq_abs] using
      abs_physicalKernelCellPairing_le ht hM₀ hK (fun _ : Unit ↦ V p) (fun _ ↦ hp) hHeat ψ hS hR ())

theorem physicalEffectiveKernelCellPairing_regional_average_of_weight
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {P : Measure A} {Q : Measure B}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t m τ : ℝ} (ht : 0 < t) (hm : 0 < m) (hτ : 0 < τ)
    (U : ScreeningPotentialSection (A × B))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) {S : Set UnitTorus} (hS : MeasurableSet S)
    {R : ℝ} (hR : 0 ≤ R) {K d w : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w)
    (hWeight : ∀ p : UnitTorus × UnitTorus, p.1 ∈ S → ‖ψ p‖ ≤ w)
    (hBound : ∀ᵐ p ∂P.prod Q, ‖effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)‖ ≤ K)
    (hCompare : let V := fun p ↦ effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)
      ∀ᵐ x ∂P, ∀ᵐ y ∂Q, ∀ᵐ y' ∂Q, ∀ z ∈ physicalKernelCellRegion S R,
        ‖physicalHeatSmoothedKernel ht (V (x,y)) z -
          physicalHeatSmoothedKernel ht (V (x,y')) z‖ ≤ d) :
    let F := physicalKernelCellPairing ht
      (fun p ↦ effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)) ψ S R
    Measurable (regionalProductAverage Q F) ∧
      (∀ s : Set A, (∫ x in s, regionalProductAverage Q F x ∂P) =
        ∫ p in Prod.fst ⁻¹' s, F p ∂P.prod Q) ∧
      (∀ᵐ p ∂P.prod Q, |F p - regionalProductAverage Q F p.1| ≤
        w * d * ((volume : Measure UnitTorus).real S *
          (volume : Measure UnitTorus).real (Metric.closedBall 0 R))) := by
  intro F
  let V (p : A × B) := effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)
  have hV (f : UnitTorusL2) : Measurable (fun p ↦ V p f) :=
    (U.measurable_effectiveAction m τ hm hτ f).fst
  have hF : Measurable F := measurable_physicalKernelCellPairing ht V hV ψ S R
  have hInt : Integrable F (P.prod Q) :=
    physicalEffectiveKernelCellPairing_integrable ht hm hτ U ψ hS hR hK hBound
  refine ⟨measurable_regionalProductAverage F hF,setIntegral_regionalProductAverage F hInt,?_⟩
  apply ae_abs_sub_regionalProductAverage_le F hF hInt
  filter_upwards [hCompare] with x hx
  filter_upwards [hx] with y hy
  filter_upwards [hy] with y' hy'
  exact abs_physicalKernelCellPairing_sub_le_of_weight ht V V ψ hS hR (x,y) (x,y') hw hWeight hy'

theorem physicalEffectiveKernelCellPairing_regional_average
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {P : Measure A} {Q : Measure B}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t m τ : ℝ} (ht : 0 < t) (hm : 0 < m) (hτ : 0 < τ)
    (U : ScreeningPotentialSection (A × B))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) {S : Set UnitTorus} (hS : MeasurableSet S)
    {R : ℝ} (hR : 0 ≤ R) {K d : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ᵐ p ∂P.prod Q, ‖effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)‖ ≤ K)
    (hCompare : let V := fun p ↦ effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)
      ∀ᵐ x ∂P, ∀ᵐ y ∂Q, ∀ᵐ y' ∂Q, ∀ z ∈ physicalKernelCellRegion S R,
        ‖physicalHeatSmoothedKernel ht (V (x,y)) z -
          physicalHeatSmoothedKernel ht (V (x,y')) z‖ ≤ d) :
    let F := physicalKernelCellPairing ht
      (fun p ↦ effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)) ψ S R
    Measurable (regionalProductAverage Q F) ∧
      (∀ s : Set A, (∫ x in s, regionalProductAverage Q F x ∂P) =
        ∫ p in Prod.fst ⁻¹' s, F p ∂P.prod Q) ∧
      (∀ᵐ p ∂P.prod Q, |F p - regionalProductAverage Q F p.1| ≤
        ‖ψ‖ * d * ((volume : Measure UnitTorus).real S *
          (volume : Measure UnitTorus).real (Metric.closedBall 0 R))) :=
  physicalEffectiveKernelCellPairing_regional_average_of_weight ht hm hτ U ψ hS hR hK
    (norm_nonneg _) (fun p _ ↦ ψ.norm_coe_le_norm p) hBound hCompare

end FixedMass
