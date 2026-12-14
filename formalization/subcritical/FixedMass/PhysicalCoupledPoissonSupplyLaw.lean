import FixedMass.PhysicalPoissonWeightedStages
import FixedMass.ScreeningSupply

/-! The stage-law phase is the phase of the same operator on the
common countable or uncountable Poisson supply. -/

open Function MeasureTheory PAM4D
open scoped BigOperators FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonSupplyLaw_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalWeightedSchedulePhase_eq_supply_integral
    {Ω I J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : I → ℕ} (L : I → ℝ) (q : ∀ i, Fin (n i) → ScreeningRadius) (i : I)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) (β : Ω → ℂ) (hβ : Measurable β) :
    let ξ (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)) := (p.1,p.2 i)
    let S := (physicalScreeningOnProduct m hm U (q i)).reindex ξ
      (measurePreserving_screeningSupply_projection L q P i).measurable
    physicalWeightedSchedulePhase P m hm U (q i) σ g s f (L i) β =
      ∫ p, β p.1 * physicalScreeningPhaseReadout m hm σ g s f (S.operator p) ∂P.prod (screeningSupply L q) := by
  intro ξ S
  let V := physicalScreeningOnProduct m hm U (q i)
  let H (p : Ω × (Fin (n i) → UnitTorusCandidate)) := β p.1 *
    physicalScreeningPhaseReadout m hm σ g s f (V.operator p)
  have hH : Measurable H := by
    have hR := measurable_terminalShiftedInverse_of_apply m hm σ V.operator V.bound_nonneg V.operator_norm_le V.operator_measurable
    apply (hβ.comp measurable_fst).mul
    unfold physicalScreeningPhaseReadout
    apply Complex.continuous_exp.measurable.comp
    apply Measurable.mul_const
    apply Measurable.const_mul
    exact Finset.measurable_sum _ fun j _ ↦ (innerSL ℂ (f j)).measurable.comp (hR.apply_continuousLinearMap (f j))
  have h := measurePreserving_screeningSupply_projection L q P i
  change (∫ p, H p ∂physicalScreeningProductLaw P (L i) (q i)) = ∫ p, H (ξ p) ∂P.prod (screeningSupply L q)
  rw [← h.map_eq]
  exact integral_map h.measurable.aemeasurable hH.aestronglyMeasurable

end
end FixedMass
