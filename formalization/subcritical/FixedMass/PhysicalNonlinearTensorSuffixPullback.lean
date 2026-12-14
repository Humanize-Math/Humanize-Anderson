import FixedMass.PhysicalNonlinearTensorSuffixTail
import FixedMass.PhysicalNonlinearEarlyPointPullback
import FixedMass.PhysicalNonlinearIntegrability

/-! Retained mixed tensor endpoint tests are transported to the original
Poisson schedule by the same prefix map in both terms. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1500000 in
theorem measureReal_centered_physicalTensorSuffix_eq_prefix
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {n ℓ e : ℕ} (h : ℓ+e ≤ n) {m r₀ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L a b rate : ℝ)
    (d : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    let q' := q ∘ Fin.castLE h
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L q'
    let U' := physicalScreeningSuffixSection m hm U q'
    let F := physicalMixedHeatTensorFunctional d f k s t hs ht
    let V (i : Fin (e+1)) (v : ℝ) (p : Ω × (Fin (ℓ+e) → UnitTorusCandidate)) :=
      F (ordinaryEffectivePath hm r₀ (U' i).operator v p)
    let Vfull (i : Fin (e+1)) (v : ℝ) (p : Ω × (Fin n → UnitTorusCandidate)) :=
      F (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q
          ((Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ).trans h)).operator v p)
    μ.real {p | rate < |centeredKernelStatistic μ (Vfull (Fin.last e) b) p-
      centeredKernelStatistic μ (Vfull 0 a) p|} =
      ν.real {p | rate < |centeredKernelStatistic ν (V (Fin.last e) b) p-
        centeredKernelStatistic ν (V 0 a) p|} := by
  intro q' μ ν U' F V Vfull
  let g := screeningPrefixView (Ω := Ω) h
  have hg : MeasurePreserving g μ ν := measurePreserving_screeningPrefixView P L h q
  have hV (i : Fin (e+1)) (v : ℝ) : Vfull i v = V i v ∘ g := by
    funext p
    dsimp only [Vfull,V,U',physicalScreeningSuffixSection,ordinaryEffectivePath,g,Function.comp_apply]
    rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningOnSchedulePrefix_operator,
      physicalScreeningPrefixOperator_comp_prefix h (Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ) hm]
  have hM (i : Fin (e+1)) (v : ℝ) : Measurable (V i v) := by
    let M := Ω × (Fin (ℓ+e) → UnitTorusCandidate)
    let S : ScreeningPotentialSection M := U' i
    let T (p : ℝ × M) := ordinaryEffectivePath hm r₀ S.operator p.1 p.2
    have hT (u : UnitTorusL2) : Measurable (fun p ↦ T p u) :=
      measurable_ordinaryEffectivePath_apply_parameter hm hr₀ S.bound_nonneg S.operator
        S.operator_norm_le S.operator_measurable u
    have hF : Measurable (fun z : ℝ × M ↦ F (T z)) :=
      measurable_physicalMixedHeatTensorFunctional_apply_family T hT d f k s t hs ht
    change Measurable ((fun z : ℝ × M ↦ F (T z)) ∘ (fun p : M ↦ (v,p)))
    exact hF.comp (measurable_const.prodMk measurable_id)
  let A := {p | rate < |centeredKernelStatistic ν (V (Fin.last e) b) p-centeredKernelStatistic ν (V 0 a) p|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (((hM _ _).sub_const _).sub ((hM _ _).sub_const _)).abs
  have hEq : {p | rate < |centeredKernelStatistic μ (Vfull (Fin.last e) b) p-
      centeredKernelStatistic μ (Vfull 0 a) p|} = g ⁻¹' A := by
    ext p
    simp only [A,mem_preimage,mem_setOf_eq,hV,
      centeredKernelStatistic_comp_measurePreserving hg _ (hM _ _)]
  rw [hEq,Measure.real_def,Measure.real_def,hg.measure_preimage hA.nullMeasurableSet]

end FixedMass
