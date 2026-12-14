import FixedMass.PoissonReferenceSpatial
import FixedMass.PhysicalInverseLocalGaussianVolume

/-! The volume factor of the physical comparison gauge gives the
fourth power of the radius in the spatially averaged reference error. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance poissonReferenceGaugeAmplitude_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem shiftedTorusRegion_unitGaugeCube (x : UnitTorus) (r A : ℝ) :
    shiftedTorusRegion (unitGaugeCube (0 : UnitTorus) r A) x = unitGaugeCube x r A := by
  ext y
  simp only [shiftedTorusRegion,unitGaugeCube,mem_setOf_eq,mem_preimage,unitCutoffGauge_sub]

theorem integral_expected_rareLocalGaugeEnergy_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (u : UnitTorus → Ω → UnitTorusL2) (u₀ : Ω → UnitTorusL2)
    (hu : Measurable (uncurry u)) (hu₀ : Measurable u₀)
    (hLaw : ∀ x, P.map (u x) = P.map u₀) {D : UnitTorus → Set Ω}
    (hD : MeasurableSet {z : UnitTorus × Ω | z.2 ∈ D z.1}) {q B : ℝ}
    (hq : 0 ≤ q) (hB₀ : 0 ≤ B) (hqD : ∀ x, P.real (D x) ≤ q) (hB : ∀ p, ‖u₀ p‖^2 ≤ B)
    (hInd : ∀ x, IndepFun ((D x).indicator (fun _ : Ω ↦ (1 : ℝ))) (u x) P) :
    (∫ x : UnitTorus, ∫ p, (D x).indicator (fun _ ↦ (1 : ℝ)) p *
      ‖restrictedTorusL2 (unitGaugeCube x r A) (measurableSet_unitGaugeCube _ _ _) (u x p)‖^2 ∂P) ≤
      q * (r*Real.sqrt A)^4 * B := by
  have h := integral_expected_rareLocalTorusEnergy_le_of_const_marginal
    (measurableSet_unitGaugeCube (0 : UnitTorus) r A) u u₀ hu hu₀ hLaw hD hq hqD hB hInd
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (volumeReal_unitGaugeCube_le (0 : UnitTorus) hr hA) hq) hB₀
  simpa only [localTorusEnergy,shiftedTorusRegion_unitGaugeCube] using h.trans h'

end FixedMass
