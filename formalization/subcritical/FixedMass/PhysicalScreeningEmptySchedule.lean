import FixedMass.PhysicalCumulantWeightedCrude
import FixedMass.OrdinaryCumulantFlow
import FixedMass.PhysicalCumulantJumpPointwise

/-! An empty screening schedule preserves the original law and the
literal initial effective cumulants. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScreeningOnProduct_empty_operator {Ω : Type*} [MeasurableSpace Ω]
    {m : ℝ} (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin 0 → ScreeningRadius)
    (ω : Ω × (Fin 0 → UnitTorusCandidate)) :
    (physicalScreeningOnProduct m hm U q).operator ω = U.operator ω.1 := by
  unfold physicalScreeningOnProduct
  rw [List.ofFn_zero]
  rfl

theorem measurePreserving_physicalScreeningProductLaw_fst {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius) :
    MeasurePreserving Prod.fst (physicalScreeningProductLaw P L q) P := by
  let ν : Measure (Fin n → UnitTorusCandidate) :=
    Measure.pi fun j => poissonCandidates unitTorusMarkedCentreLaw ((q j).poissonRate L)
  letI (j : Fin n) : IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw ((q j).poissonRate L)) :=
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q j).poissonRate L)
  haveI : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  change MeasurePreserving Prod.fst (P.prod ν) P
  refine ⟨measurable_fst,?_⟩
  rw [Measure.map_fst_prod,measure_univ,one_smul]

theorem physicalRelativeCumulant_empty_schedule_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r t : ℝ}
    (hm : 0 < m) (hr : 0 < r) (ht : 0 < t) (U : ScreeningPotentialSection Ω)
    (L : ℝ) (q : Fin 0 → ScreeningRadius) {n : ℕ} (e : I × Bool ≃ Fin (n+1)) (z : Fin n → UnitTorus) :
    let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
    let V (ω : Ω) := effectivePotential K (U.operator ω)
    let W (ω : Ω × (Fin 0 → UnitTorusCandidate)) :=
      effectivePotential K ((physicalScreeningOnProduct m hm U q).operator ω)
    physicalRelativeCumulant (physicalScreeningProductLaw P L q) ht (fun _ ↦ W) e z =
      physicalRelativeCumulant P ht (fun _ ↦ V) e z := by
  intro K V W
  let x := Fin.cons 0 z ∘ e
  let X (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (x (i,false),x (i,true))
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hX (i : I) : Measurable (X i) :=
    measurable_kernelPair hV (physicalHeatVector ht (x (i,false))) (physicalHeatVector ht (x (i,true)))
  have hW : W = V ∘ Prod.fst := by
    funext ω
    exact congrArg (effectivePotential K) (physicalScreeningOnProduct_empty_operator hm U q ω)
  rw [hW]
  exact uvOrderedCumulant_comp_measurePreserving (measurePreserving_physicalScreeningProductLaw_fst P L q) X hX

end FixedMass
