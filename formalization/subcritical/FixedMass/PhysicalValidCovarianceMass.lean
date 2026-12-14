import FixedMass.PhysicalMeanProfileOrder
import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalCumulantWeightedJump

/-! Equality of the physical covariance mass with its relative integral
when coercivity is supplied on the valid-mark representative. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalValidCovarianceMassUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem integral_physicalRelativeCumulant_eq_arityFullMass_of_validGap
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r t δ B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (ht : 0 < t) (hδ : 0 < δ)
    (hB : 0 ≤ B) (hε : 0 < ε) (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
    {k : ℕ} (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    let μ := physicalScreeningProductLaw P L Q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε counterterm
      (φ.sample W ε) (φ.measurable_sample W ε)) Q
    let V (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω)
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator (validScreeningSample p))) →
    (∫ z,physicalRelativeCumulant μ ht (fun _ : Fin k ↦ V) e z) =
      physicalArityFullMass μ ht V k := by
  intro μ U V hGap
  let V' := V ∘ validScreeningSample
  let c := δ/r^2
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos hr)
  let D := U.bound+U.bound^2*c⁻¹
  have hD : 0 ≤ D := add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc.le))
  have hB' (ω : Ω × (Fin n → UnitTorusCandidate)) : ‖V' ω‖ ≤ D := by
    let p := validScreeningSample ω
    have h := (effective_fields_norm_le hm (pow_pos hr 2) hc (U.operator p)
      (U.operator_inner_symmetric p) (hGap ω)).1
    exact h.trans (add_le_add (U.operator_norm_le p) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le p) _) (inv_nonneg.mpr hc.le)))
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V' ω f) :=
    (measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le
      U.operator_measurable m (r^2) hm (pow_pos hr 2) f).comp measurable_validScreeningSample
  have hF : physicalHeatCumulant μ ht (fun _ : Fin k ↦ V') =
      physicalHeatCumulant μ ht (fun _ : Fin k ↦ V) :=
    physicalHeatCumulant_comp_validScreeningSample P L Q ht _
  have hSta (a : UnitTorus) (x : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (fun _ : Fin k ↦ V') ((a+·) ∘ x) =
        physicalHeatCumulant μ ht (fun _ : Fin k ↦ V') x := by
    rw [hF]
    exact physicalEffectiveCumulant_translate ht φ W m (r^2) hm (pow_pos hr 2)
      hB hε strength counterterm L Q (fun _ : Fin k ↦ false) x a
  let F := physicalHeatCumulant μ ht (fun _ : Fin k ↦ V')
  have hFC : Continuous F := continuous_physicalHeatCumulant_of_operator_bound μ ht hD _
    (fun _ ↦ hV) (fun _ ↦ hB')
  have h := wilsonEndpointRelativeMass_eq_global e.symm F hFC hSta
  have he : (∫ z,physicalRelativeCumulant μ ht (fun _ : Fin k ↦ V') e z) =
      physicalArityFullMass μ ht V' k := by
    simpa only [one_pow,one_smul,F,physicalArityFullMass,physicalRelativeCumulant] using h
  unfold physicalRelativeCumulant physicalArityFullMass at he ⊢
  simpa only [hF] using he

theorem integral_physicalRelativeCovariance_eq_arityFullMass_of_validGap
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r t δ B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (ht : 0 < t) (hδ : 0 < δ)
    (hB : 0 ≤ B) (hε : 0 < ε) (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius) :
    let μ := physicalScreeningProductLaw P L Q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε counterterm
      (φ.sample W ε) (φ.measurable_sample W ε)) Q
    let V (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω)
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator (validScreeningSample p))) →
    (∫ z,physicalRelativeCumulant μ ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder z) =
      physicalArityFullMass μ ht V 2 := by
  exact integral_physicalRelativeCumulant_eq_arityFullMass_of_validGap φ W hm hr ht hδ
    hB hε strength counterterm L Q coarseCovarianceOrder

end FixedMass
