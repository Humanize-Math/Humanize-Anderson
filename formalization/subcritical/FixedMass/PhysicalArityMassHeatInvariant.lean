import FixedMass.PhysicalArityMassModels

/-! Changing the heat time on external endpoints leaves the one- and
two-slot physical zero modes unchanged. -/

open MeasureTheory
open scoped FixedMass

noncomputable section
namespace FixedMass

theorem physicalArityFullMass_one_eq_of_heat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t u M : ℝ} (ht : 0 < t) (hu : 0 < u) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (hB : ∀ ω, ‖V ω‖ ≤ M) :
    physicalArityFullMass P ht V 1 = physicalArityFullMass P hu V 1 :=
  (physicalArityFullMass_one_eq_testedMean P ht hM V hV hB).trans
    (physicalArityFullMass_one_eq_testedMean P hu hM V hV hB).symm

theorem physicalArityFullMass_two_eq_of_heat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t u M : ℝ} (ht : 0 < t) (hu : 0 < u) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (hB : ∀ ω, ‖V ω‖ ≤ M) :
    physicalArityFullMass P ht V 2 = physicalArityFullMass P hu V 2 :=
  (physicalArityFullMass_two_eq_testedCovariance P ht hM V hV hB).trans
    (physicalArityFullMass_two_eq_testedCovariance P hu hM V hV hB).symm

end FixedMass
