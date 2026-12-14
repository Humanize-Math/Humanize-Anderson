import FixedMass.PhysicalMarkedTreeClockBounds
import FixedMass.PhysicalThirdDefectTransport
import FixedMass.PhysicalMarkedMixedGenerator

/-! Extra physical endpoint heat transports a frozen marked generator
and both of the free marked tree profiles exactly. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedTransportFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

private theorem physicalMarkedSmoothedRaw_transport {t d : ℝ} (ht : 0 < t) (hd : 0 < d)
    (μ : Bool → Measure (Fin 3 → UnitTorus)) [∀ f, IsFiniteMeasure (μ f)] :
    let F (u : ℝ) (f : Bool) := compactRelativeMeasureSmoothing4 1 u (μ f) (fun _ => 1)
    compactRelativeSmoothing4 1 d (fun z => F t false z+F t true z) =
      fun z => F (d+t) false z+F (d+t) true z := by
  intro F
  have hI (f : Bool) : Integrable (F t f) :=
    (compactRelativeMeasureSmoothing4_continuous_constant ht (μ f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hEq : (fun z => F t false z+F t true z) = fun z => ∑ f : Bool,F t f z := by
    funext z
    simp only [Fintype.sum_bool,add_comm]
  rw [hEq,compactRelativeSmoothing4_finset_sum_integrable hd _ _ (fun f _ => hI f)]
  have hF (f : Bool) : compactRelativeSmoothing4 1 d (F t f) = F (d+t) f :=
    funext (compactRelativeMeasureSmoothing4_transport hd ht (μ f) (integrable_const (1:ℂ)))
  simp_rw [hF]
  funext z
  simp only [Fintype.sum_bool,add_comm]

theorem physicalMarkedMixedTreeFixedHeat_transport {t d τ : ℝ} (ht : 0 < t) (hd : 0 < d)
    (markedFirst : Bool) :
    compactRelativeSmoothing4 1 d (physicalMarkedMixedTreeFixedHeat markedFirst t τ) =
      physicalMarkedMixedTreeFixedHeat markedFirst (d+t) τ := by
  let μ (f : Bool) := physicalMarkedMixedRaw τ markedFirst f
  letI (f : Bool) : IsFiniteMeasure (μ f) := physicalMarkedMixedRaw_isFiniteMeasure τ markedFirst f
  exact physicalMarkedSmoothedRaw_transport ht hd μ

theorem physicalMarkedMixedTreeFixedHeatDerivative_transport {t d τ : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hτ : 0 < τ) (markedFirst : Bool) :
    compactRelativeSmoothing4 1 d (physicalMarkedMixedTreeFixedHeatDerivative markedFirst t τ) =
      physicalMarkedMixedTreeFixedHeatDerivative markedFirst (d+t) τ := by
  let k (x : UnitTorus) := 2*τ*compactTorusHeat4 1 τ x
  have hk : Continuous k := continuous_const.mul (uvCompactTorusHeat4_continuous hτ)
  have hkI : Integrable k := hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk₀ (x : UnitTorus) : 0 ≤ k x := mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _)
  let μ (f : Bool) := physicalMarkedMixedRawDerivative τ markedFirst f
  letI (f : Bool) : IsFiniteMeasure (μ f) := physicalMarkedMixedDensity_isFiniteMeasure k hkI hk₀ markedFirst f
  exact physicalMarkedSmoothedRaw_transport ht hd μ

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedInsertion_resmooth {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t d M : ℝ} (ht : 0 < t) (hd : 0 < d) (hM : 0 ≤ M)
    (V J A B : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hA : ∀ f, Measurable (fun ω => A ω f)) (hB : ∀ f, Measurable (fun ω => B ω f))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M)
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M) (i : Fin 2)
    (hS : ∀ a x, physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) i (fun ω => A ω*H*B ω))
        ((a+·) ∘ x) =
      physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) i (fun ω => A ω*H*B ω)) x) :
    compactRelativeSmoothing4 1 d (physicalMarkedMixedInsertion P ht V J A B H i) =
      physicalMarkedMixedInsertion P (add_pos hd ht) V J A B H i := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let C := M+M*‖H‖*M
  have hC : M ≤ C := le_add_of_nonneg_right (by positivity)
  let U := Function.update (![J,V] : Fin 2 → _) i (fun ω => A ω*H*B ω)
  have hUm (j : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => U j ω f) := by
    by_cases hj : j=i
    · subst j
      simp only [U,Function.update_self]
      exact measurable_operator_apply_random A hA (H.measurable.comp (hB f))
    · rw [show U j = (![J,V] : Fin 2 → _) j from Function.update_of_ne hj _ _]
      fin_cases j
      · exact hJ f
      · exact hV f
  have hUb (j : Fin 2) (ω : Ω) : ‖U j ω‖ ≤ C := by
    by_cases hj : j=i
    · subst j
      simp only [U,Function.update_self]
      refine ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hAb ω) (norm_nonneg _))) (hBb ω) (norm_nonneg _) (by positivity))).trans ?_
      exact le_add_of_nonneg_left hM
    · rw [show U j = (![J,V] : Fin 2 → _) j from Function.update_of_ne hj _ _]
      fin_cases j
      · exact (hJb ω).trans hC
      · exact (hVb ω).trans hC
  funext x
  exact (physicalRelativeCumulant_resmooth P hd ht (hM.trans hC) U hUm hUb coarseCovarianceOrder hS x).symm

end FixedMass
