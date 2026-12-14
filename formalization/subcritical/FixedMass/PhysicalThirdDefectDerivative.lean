import FixedMass.PhysicalThirdDefectClock
import FixedMass.PhysicalArityMassHeatInvariant
import FixedMass.PhysicalCumulantMassDerivative

/-! Differentiate the actual third cumulant minus the principal tree
with the exterior heat time fixed at the observation radius. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalThirdDefectAtHeat_hasDerivAt {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t s d M D : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hT : 0 < t)
    (hd : 0 < d) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω*cutoffGreenLog m hm r₀ u))
    (hVb : ∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D)
    (hHeat : ∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr₀ u‖ ≤ D)
    (z : Fin 5 → UnitTorus) :
    let e := taggedThirdCompleteEndpointOrder4.symm
    let τ := cutoffTime r₀ s
    let V := ordinaryEffectivePath hm r₀ U
    let b (u : ℝ) := physicalArityFullMass P hT (V u) 2
    let db := ∫ x : Fin 2 × Bool → UnitTorus, physicalFrozenCumulantGenerator P hm hr₀ hT U x s
    let G := cutoffHeatLog m hr₀ s
    let S (x : Fin 5 → UnitTorus) := ∑ q : Fin 3,
      physicalRelativeCumulant P hT (ordinaryGeneratorSlots (V s) G q) e x
    let p := (Real.exp (-(m*τ)) : ℂ)
    let W := physicalThirdTreeAtHeat t τ
    let dW := physicalThirdTreeDerivativeAtHeat t τ
    HasDerivAt (fun u ↦ physicalRelativeCumulant P hT (fun _ : Fin 3 ↦ V u) e z -
      (b u)^2*physicalThirdTreeAtHeat t (cutoffTime r₀ u) z)
      ((S z-p*(b s)^2*dW z) + (p-1)*(b s)^2*dW z-2*b s*db*W z) s := by
  intro e τ V b db G S p W dW
  have hb : HasDerivAt b db s :=
    physicalHeatCumulant_fullMass_hasDerivAt (I := Fin 2) P hm hr₀ hT hd hM hD U hU hApply
      hUnit hVb hHeat
  have hb₂ : HasDerivAt (fun u ↦ (b u)^2) (2*b s*db) s := by
    rw [show (2 : ℂ)*b s*db = db*b s+b s*db by ring]
    simpa only [pow_two] using hb.mul hb
  have hTree := physicalThirdTreeAtHeat_mul_hasDerivAt hr₀ hT z hb₂
  let x := Fin.cons (α := fun _ ↦ UnitTorus) 0 z ∘ e
  have hC := physicalHeatCumulant_hasDerivAt_frozenGenerator (I := Fin 3) P hm hr₀ hT hd hM hD U
    hU hApply hUnit hVb hHeat x
  have hEq : physicalFrozenCumulantGenerator P hm hr₀ hT U x s = S z := by
    rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    rfl
  rw [hEq] at hC
  have hh := hC.sub hTree
  convert hh using 1
  change _ = S z - (2*b s*db*W z+(b s)^2*dW z)
  ring

end FixedMass
