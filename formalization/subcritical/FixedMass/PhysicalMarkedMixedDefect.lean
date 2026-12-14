import FixedMass.PhysicalMarkedMixedGenerator
import FixedMass.PhysicalMarkedMixedTreeDerivative

/-! The mixed defect in §4.4, at a fixed observation heat time, along
the true marked and ordinary effective paths. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedMixedSourceAtHeat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (V J : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (z : Fin 3 → UnitTorus) : ℂ :=
  physicalMarkedMixedInsertion P ht V J J V H 0 z+physicalMarkedMixedInsertion P ht V J V J H 0 z+
    physicalMarkedMixedInsertion P ht V J V V H 1 z

def physicalMarkedMixedDefectAtHeat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ t : ℝ} (hm : 0 < m) (ht : 0 < t) (U : Ω → UnitTorusOperator)
    (b j : ℝ → ℂ) (s : ℝ) (z : Fin 3 → UnitTorus) : ℂ :=
  physicalRelativeCumulant P ht (physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U s) coarseCovarianceOrder z-
    b s*j s*physicalMarkedMixedTreeFixedHeat true t (cutoffTime r₀ s) z

def physicalMarkedMixedGeneratorRemainderAtHeat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m t : ℝ} (ht : 0 < t) (V J : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (τ : ℝ) (b j : ℂ) (z : Fin 3 → UnitTorus) : ℂ :=
  physicalMarkedMixedSourceAtHeat P ht V J H z-
    (Real.exp (-(m*τ)) : ℂ)*(b*j)*physicalMarkedMixedTreeFixedHeatDerivative true t τ z

set_option maxHeartbeats 1500000 in
theorem physicalMarkedMixedDefectAtHeat_hasDerivAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t s δ M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hUnit : ∀ v ∈ Metric.ball s δ, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ v))
    (hV : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U v ω‖ ≤ D)
    (hJ : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)‖ ≤ D)
    (hH : ∀ v ∈ Metric.ball s δ, ‖cutoffHeatLog m hr v‖ ≤ D)
    {b j : ℝ → ℂ} {db dj : ℂ} (hb : HasDerivAt b db s) (hj : HasDerivAt j dj s)
    (z : Fin 3 → UnitTorus) :
    let τ := cutoffTime r₀ s
    let V := ordinaryEffectivePath hm r₀ U s
    let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
    let E := physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J (cutoffHeatLog m hr s) τ (b s) (j s)
    HasDerivAt (fun v => physicalMarkedMixedDefectAtHeat (r₀ := r₀) P hm ht U b j v z)
      (E z+((Real.exp (-(m*τ)):ℂ)-1)*(b s*j s)*physicalMarkedMixedTreeFixedHeatDerivative true t τ z-
        (db*j s+b s*dj)*physicalMarkedMixedTreeFixedHeat true t τ z) s := by
  intro τ V J E
  have h := physicalMarkedMixedPair_hasDerivAt_insertions P hm hr ht hδ hM hD U hU hApply
    hUnit hV hJ hH z
  let F (v : ℝ) := physicalRelativeCumulant P ht (physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U v)
    coarseCovarianceOrder z
  have hF : HasDerivAt F (E z+(Real.exp (-(m*τ)):ℂ)*(b s*j s)*
      physicalMarkedMixedTreeFixedHeatDerivative true t τ z) s := by
    dsimp only [E,physicalMarkedMixedGeneratorRemainderAtHeat]
    rw [sub_add_cancel]
    exact h
  exact physicalMarkedMixedTreeFixedHeat_subtraction hr ht s true z m hb hj hF

end FixedMass
