import FixedMass.PhysicalMarkedMixedDefect
import FixedMass.PhysicalCumulantMassDerivative
import FixedMass.PhysicalArityMassHeatInvariant
import FixedMass.MarkedCumulantFlow

/-! The mixed defect equation with both coefficients tied to the
physical marked zero mode and ordinary covariance mass. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem physicalMarkedZeroMode_hasDerivAt_frozen {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ s δ M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hUnit : ∀ v ∈ Metric.ball s δ, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ v))
    (hVb : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U v ω‖ ≤ D)
    (hJb : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)‖ ≤ D)
    (hHb : ∀ v ∈ Metric.ball s δ, ‖cutoffHeatLog m hr v‖ ≤ D) :
    let e := torusOperatorMode 1 (0:Grid 4)
    let V := ordinaryEffectivePath hm r₀ U s
    let J (v : ℝ) (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)
    let H := cutoffHeatLog m hr s
    let j (v : ℝ) := ∫ ω,kernelPair (J v ω) e e ∂P
    let dj := ∫ ω,kernelPair (J s ω*H*V ω+V ω*H*J s ω) e e ∂P
    HasDerivAt j dj s := by
  intro e V J H j dj
  have h := marked_tested_cumulant_derivative (I := Fin 1) (p := P) hm hr hδ hM hD
    U hU hApply hUnit hVb hJb hHb 0 (fun _ => e) (fun _ => e)
  dsimp only at h
  simp only [Fin.sum_univ_one,Function.update_self,uvOrderedCumulant_fin_one,if_true] at h
  exact h

set_option maxHeartbeats 1600000 in
theorem physicalMarkedMixedPhysicalDefect_hasDerivAt {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t s δ M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hUnit : ∀ v ∈ Metric.ball s δ, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ v))
    (hVb : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U v ω‖ ≤ D)
    (hJb : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)‖ ≤ D)
    (hHb : ∀ v ∈ Metric.ball s δ, ‖cutoffHeatLog m hr v‖ ≤ D)
    (z : Fin 3 → UnitTorus) :
    let τ := cutoffTime r₀ s
    let e := torusOperatorMode 1 (0:Grid 4)
    let V := ordinaryEffectivePath hm r₀ U
    let J (v : ℝ) (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)
    let H := cutoffHeatLog m hr s
    let b (v : ℝ) := physicalArityFullMass P ht (V v) 2
    let db := ∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator P hm hr ht U x s
    let j (v : ℝ) := ∫ ω,kernelPair (J v ω) e e ∂P
    let dj := ∫ ω,kernelPair (J s ω*H*V s ω+V s ω*H*J s ω) e e ∂P
    let E := physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht (V s) (J s) H τ (b s) (j s)
    HasDerivAt (fun v => physicalMarkedMixedDefectAtHeat (r₀ := r₀) P hm ht U b j v z)
      (E z+((Real.exp (-(m*τ)):ℂ)-1)*(b s*j s)*physicalMarkedMixedTreeFixedHeatDerivative true t τ z-
        (db*j s+b s*dj)*physicalMarkedMixedTreeFixedHeat true t τ z) s := by
  intro τ e V J H b db j dj E
  have hb : HasDerivAt b db s :=
    physicalHeatCumulant_fullMass_hasDerivAt (I := Fin 2) P hm hr ht hδ hM hD U hU hApply hUnit hVb hHb
  have hj : HasDerivAt j dj s :=
    physicalMarkedZeroMode_hasDerivAt_frozen P hm hr hδ hM hD U hU hApply hUnit hVb hJb hHb
  exact physicalMarkedMixedDefectAtHeat_hasDerivAt P hm hr ht hδ hM hD U hU hApply hUnit hVb hJb hHb hb hj z

end FixedMass
