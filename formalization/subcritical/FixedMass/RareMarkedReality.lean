import FixedMass.RareMarkedCommutator
import FixedMass.PhysicalEffectiveKernelReal

/-! Reality of the actual marked response. -/

open Filter Function MeasureTheory PAM4D
open scoped ComplexConjugate InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem terminalSmoothing_conjugation_commutes {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (u : UnitTorusL2) :
    unitTorusL2Conjugation (terminalSmoothing α τ hα.le hτ u) =
      terminalSmoothing α τ hα.le hτ (unitTorusL2Conjugation u) := by
  rw [terminalSmoothing_eq_torusFourierHeat hα.le hτ]
  let t := α*τ
  have ht : 0 < t := mul_pos hα hτ
  let S := torusFourierHeat (L := 1) t ht.le
  let J := unitTorusL2Conjugation
  change J (S u) = S (J u)
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (S u),
    physicalHeat_apply_eventuallyEq_inner (L := 1) ht u,
    physicalHeat_apply_eventuallyEq_inner (L := 1) ht (J u)] with x h₁ h₂ h₃
  change J (S u) x = S (J u) x
  rw [h₁,h₂,h₃]
  rw [← inner_unitTorusL2Conjugation,unitTorusL2Conjugation_physicalHeatVector ht x]

theorem physical_marked_conjugation_commutes {Ω : Type*} [MeasurableSpace Ω]
    {m α τ : ℝ} (hm : 0 < m) (hα : 0 < α) (hτ : 0 < τ)
    (U : ScreeningPotentialSection Ω) (sample : Ω)
    (hInv : IsUnit (1 - U.operator sample*cutoffGreen m τ hm hτ)) (u : UnitTorusL2) :
    let K := cutoffGreen m τ hm hτ
    let W := (1+K*effectivePotential K (U.operator sample))*terminalSmoothing α τ hα.le hτ
    unitTorusL2Conjugation (W u) = W (unitTorusL2Conjugation u) := by
  intro K W
  let H := terminalSmoothing α τ hα.le hτ
  let J := unitTorusL2Conjugation
  let V := effectivePotential K (U.operator sample)
  have hK (v : UnitTorusL2) : J (K v) = K (J v) := cutoffGreen_conjugation_commutes hm hτ v
  have hV (v : UnitTorusL2) : J (V v) = V (J v) :=
    effectivePotential_conjugation_commutes hm hτ hInv (U.operator_conjugation_commutes sample) v
  have hH (v : UnitTorusL2) : J (H v) = H (J v) := terminalSmoothing_conjugation_commutes hα hτ v
  change J (H u+K (V (H u))) = H (J u)+K (V (H (J u)))
  rw [map_add,hK,hV,hH]

end FixedMass
