import FixedMass.PhysicalHeatCumulantSymmetry

/-! Stationarity of each actual one-slot heat kernel mean, including
the marked resolvent kernel on the same screening sample. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physicalEffectiveHeatKernel_mean_translate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t B ε : ℝ} (ht : 0 < t)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (marked : Bool) (a : UnitTorus) (z : UnitTorus × UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C
      (φ.sample W ε) (φ.measurable_sample W ε)) q
    let K := cutoffGreen m τ hm hτ
    let V (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      if marked then effectiveMarked K (U.operator ω) else effectivePotential K (U.operator ω)
    (∫ ω,physicalHeatSmoothedKernel ht (V ω) (a+z.1,a+z.2) ∂μ) =
      ∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂μ := by
  intro μ U K V
  let x (i : Fin 1 × Bool) := if i.2 then z.2 else z.1
  have h := physicalEffectiveCumulant_translate ht φ W m τ hm hτ hB hε strength C L q
    (fun _ : Fin 1 ↦ marked) x a
  simpa only [physicalEffectiveCumulant,physicalHeatCumulant,uvOrderedCumulant_fin_one,
    Function.comp_apply,x,Bool.false_eq_true,if_false,if_true,V,K] using h

end FixedMass
