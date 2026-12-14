import FixedMass.PhysicalArityMassHeatInvariant
import FixedMass.PhysicalArityProfileValidMarks

/-! The two physical diagonal masses are independent of observation
heat on the raw Poisson law whenever the valid marks have a gap. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalValidMassHeatInvariantUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalArityFullMass_one_two_eq_of_heat_of_validGap
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r t u δ : ℝ} (hm : 0 < m) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hδ : 0 < δ)
    (init : ScreeningPotentialSection Ω) (L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius) :
    let μ := physicalScreeningProductLaw P L Q
    let U := physicalScreeningOnProduct m hm init Q
    let V := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ U.operator
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator (validScreeningSample p))) →
    physicalArityFullMass μ ht V 1 = physicalArityFullMass μ hu V 1 ∧
      physicalArityFullMass μ ht V 2 = physicalArityFullMass μ hu V 2 := by
  intro μ U V hGap
  let V' := V ∘ validScreeningSample
  let c := δ/r^2
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos hr)
  let D := U.bound+U.bound^2*c⁻¹
  have hD : 0 ≤ D := add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc.le))
  have hB (ω : Ω × (Fin n → UnitTorusCandidate)) : ‖V' ω‖ ≤ D := by
    let p := validScreeningSample ω
    have h := (effective_fields_norm_le hm (pow_pos hr 2) hc (U.operator p)
      (U.operator_inner_symmetric p) (hGap ω)).1
    exact h.trans (add_le_add (U.operator_norm_le p) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le p) _) (inv_nonneg.mpr hc.le)))
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V' ω f) :=
    (measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le
      U.operator_measurable m (r^2) hm (pow_pos hr 2) f).comp measurable_validScreeningSample
  have hMass (k : ℕ) {v : ℝ} (hv : 0 < v) : physicalArityFullMass μ hv V' k = physicalArityFullMass μ hv V k := by
    unfold physicalArityFullMass
    rw [physicalHeatCumulant_comp_validScreeningSample P L Q hv (fun _ : Fin k ↦ V)]
  exact ⟨((hMass 1 ht).symm.trans (physicalArityFullMass_one_eq_of_heat μ ht hu hD V' hV hB)).trans (hMass 1 hu),
    ((hMass 2 ht).symm.trans (physicalArityFullMass_two_eq_of_heat μ ht hu hD V' hV hB)).trans (hMass 2 hu)⟩

end FixedMass
