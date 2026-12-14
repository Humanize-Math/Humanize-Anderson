import FixedMass.PhysicalFixedMassIndependentObservable

/-! Pulling both copies of the white noise back along a measure-preserving
map preserves the full joint limiting law on the native strong duals. -/

open Function MeasureTheory PAM4D
open scoped FixedMass

namespace FixedMass

local instance independentLimitPullback_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance independentLimitPullback_nativeMeasurable :
    MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
local instance independentLimitPullback_nativeBorel :
    BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

theorem fixedMassCanonicalIndependentLimitNativeLaw_pullback {Ω Ξ : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
    {π : Ξ → Ω} (hπ : MeasurePreserving π (Q : Measure Ξ) (P : Measure Ω))
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) :
    fixedMassCanonicalIndependentLimitNativeLaw Q φ (W.pullback hπ) hm strength =
      fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength := by
  have hProd : MeasurePreserving (Prod.map π π)
      ((Q : Measure Ξ).prod (Q : Measure Ξ)) ((P : Measure Ω).prod (P : Measure Ω)) := by
    refine ⟨hπ.measurable.prodMap hπ.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ hπ.measurable hπ.measurable, hπ.map_eq]
  apply ProbabilityMeasure.toMeasure_injective
  let F := fixedMassCanonicalIndependentLimitNative P W hm strength
  have hF : Measurable F := measurable_fixedMassCanonicalIndependentLimitNative P W hm strength
  change ((Q : Measure Ξ).prod (Q : Measure Ξ)).map (F ∘ Prod.map π π) =
    ((P : Measure Ω).prod (P : Measure Ω)).map F
  rw [← Measure.map_map hF hProd.measurable, hProd.map_eq]

end FixedMass
