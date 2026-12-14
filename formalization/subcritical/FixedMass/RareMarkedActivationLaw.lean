import FixedMass.RareMarkedPhysicalHistory
import FixedMass.PhysicalContinuationTails

/-! The activation event has the same probability on the full schedule
and its genuine pre-modification prefix. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareMarkedActivationLawUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem activationEnergy_reindex
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (T : Ξ → Ω) (hT : Measurable T) (p : Ξ) :
    screeningEnergy m hm q (U.reindex T hT) p 0 = screeningEnergy m hm q U (T p) 0 := by
  unfold screeningEnergy
  rw [U.operator_reindex]

private theorem activationEnergy_measurable_centre
    {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (x : UnitTorus) :
    Measurable (fun p : Ω => screeningEnergy m hm q U p x) := by
  change Measurable ((fun p : Ω × UnitTorus => screeningEnergy m hm q U p.1 p.2) ∘
    (fun p : Ω => (p,x)))
  exact (measurable_screeningEnergy m hm q U).comp (measurable_prodMk_right (y := x))

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem measureReal_physicalMarkedActivation_preimage_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    {n : ℕ} (q : Fin n → ScreeningRadius) (i : Fin n) :
    let pre := physicalScreeningOnSchedulePrefix m hm U q (Nat.le_of_lt i.isLt)
    (physicalScreeningProductLaw P L q).real {p | screeningEnergy m hm (q i) pre p 0 < 5*(q i).delta} =
      physicalContinuationActivationProbability P L m hm U (physicalStagePrefix q i) := by
  intro pre
  let g := screeningPrefixView (Ω := Ω) (Nat.le_of_lt i.isLt)
  let q₀ := q ∘ Fin.castLE (Nat.le_of_lt i.isLt)
  let U₀ := physicalScreeningOnProduct m hm U q₀
  let A : Set (Ω × (Fin i.val → UnitTorusCandidate)) :=
    {p | screeningEnergy m hm (q i) U₀ p 0 < 5*(q i).delta}
  have hg := measurePreserving_screeningPrefixView P L (Nat.le_of_lt i.isLt) q
  have hMeas := activationEnergy_measurable_centre m hm (q i) U₀ 0
  have hA : MeasurableSet A := measurableSet_lt hMeas measurable_const
  have hEq : {p | screeningEnergy m hm (q i) pre p 0 < 5*(q i).delta} = g ⁻¹' A := by
    ext p
    change screeningEnergy m hm (q i) pre p 0 < 5*(q i).delta ↔
      screeningEnergy m hm (q i) U₀ (g p) 0 < 5*(q i).delta
    change screeningEnergy m hm (q i) (U₀.reindex g hg.measurable) p 0 < _ ↔ _
    rw [activationEnergy_reindex]
  have hq₀ : physicalStagePrefix q i ∘ Fin.castSucc = q₀ := funext fun _ => congrArg q (Fin.ext rfl)
  have hqLast : physicalStagePrefix q i (Fin.last i.val) = q i := congrArg q (Fin.ext rfl)
  calc
    _ = ((physicalScreeningProductLaw P L q) (g ⁻¹' A)).toReal :=
      congrArg (fun E => (physicalScreeningProductLaw P L q).real E) hEq
    _ = ((physicalScreeningProductLaw P L q₀) A).toReal :=
      congrArg ENNReal.toReal (hg.measure_preimage hA.nullMeasurableSet)
    _ = _ := by
      unfold physicalContinuationActivationProbability
      rw [hq₀,hqLast]
      rfl

end FixedMass
