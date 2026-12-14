import FixedMass.MarkedCumulantFlow
import FixedMass.PhysicalHeatCumulant

/-! Fixed observation heat applied to the mixed cumulant equation
with one marked operator. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedHeatCumulantFlowUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedEffectiveSlots {Ω I : Type*} (mark : I)
    {m : ℝ} (hm : 0 < m) (r₀ : ℝ) (U : Ω → UnitTorusOperator) (s : ℝ) :
    I → Ω → UnitTorusOperator :=
  fun i ω ↦ if i = mark then effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
    else ordinaryEffectivePath hm r₀ U s ω

def physicalMarkedGeneratorSlots {Ω I : Type*} (mark : I)
    {m r₀ : ℝ} (hm : 0 < m) (hr : 0 < r₀) (U : Ω → UnitTorusOperator) (s : ℝ) (i : I) :
    I → Ω → UnitTorusOperator :=
  let V := ordinaryEffectivePath hm r₀ U s
  let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
  let H := cutoffHeatLog m hr s
  update (physicalMarkedEffectiveSlots mark hm r₀ U s) i (fun ω ↦
    if i = mark then J ω*H*V ω+V ω*H*J ω else V ω*H*V ω)

set_option maxHeartbeats 1300000 in
theorem physicalMarkedHeatCumulant_hasDerivAt {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t s δ M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ u, Measurable (fun ω ↦ U ω u))
    (hUnit : ∀ v ∈ Metric.ball s δ, ∀ ω, IsUnit (1 - U ω*cutoffGreenLog m hm r₀ v))
    (hV : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U v ω‖ ≤ D)
    (hJ : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)‖ ≤ D)
    (hH : ∀ v ∈ Metric.ball s δ, ‖cutoffHeatLog m hr v‖ ≤ D)
    (mark : I) (x : I × Bool → UnitTorus) :
    HasDerivAt (fun v ↦ physicalHeatCumulant P ht (physicalMarkedEffectiveSlots mark hm r₀ U v) x)
      (∑ i, physicalHeatCumulant P ht (physicalMarkedGeneratorSlots mark hm hr U s i) x) s := by
  let f (i : I) := physicalHeatVector ht (x (i,false))
  let g (i : I) := physicalHeatVector ht (x (i,true))
  have h := marked_tested_cumulant_derivative (p := P) hm hr hδ hM hD U hU hApply
    hUnit hV hJ hH mark f g
  apply h.congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  unfold physicalHeatCumulant physicalMarkedGeneratorSlots
  congr 1
  funext j ω
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    rfl
  · simp only [Function.update_of_ne hj]
    rfl

end FixedMass
