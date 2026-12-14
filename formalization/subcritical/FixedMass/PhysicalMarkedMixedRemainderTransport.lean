import FixedMass.PhysicalMarkedMixedDefect
import FixedMass.PhysicalMarkedMixedTransport
import FixedMass.CumulantWeightedTransport

/-! The exact heat transport and normalized radius gain for the
physical mixed generator after its leading tree has been removed. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedRemainderTransportFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

set_option maxHeartbeats 1500000 in
theorem physicalMarkedMixedRemainder_resmooth {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {m t d τ M : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hτ : 0 < τ) (hM : 0 ≤ M) (V J : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M)
    (b j : ℂ) :
    let F (u : ℝ) (hu : 0 < u) (k : Fin 3) : (Fin 3 → UnitTorus) → ℂ :=
      ![physicalMarkedMixedInsertion P hu V J J V H 0,
        physicalMarkedMixedInsertion P hu V J V J H 0,physicalMarkedMixedInsertion P hu V J V V H 1] k
    (∀ k, Integrable (F t ht k)) →
    (∀ a x, physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => J ω*H*V ω))
        ((a+·) ∘ x) =
      physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => J ω*H*V ω)) x) →
    (∀ a x, physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => V ω*H*J ω))
        ((a+·) ∘ x) =
      physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => V ω*H*J ω)) x) →
    (∀ a x, physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 1 (fun ω => V ω*H*V ω))
        ((a+·) ∘ x) =
      physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 1 (fun ω => V ω*H*V ω)) x) →
    compactRelativeSmoothing4 1 d (physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J H τ b j) =
      physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P (add_pos hd ht) V J H τ b j := by
  intro F hI hS₀ hS₁ hS₂
  let c : ℂ := (Real.exp (-(m*τ)) : ℂ)*(b*j)
  let W (u : ℝ) := physicalMarkedMixedTreeFixedHeatDerivative true u τ
  have hW : Integrable (W t) := by
    let k (y : UnitTorus) := 2*τ*compactTorusHeat4 1 τ y
    have hk : Continuous k := continuous_const.mul (uvCompactTorusHeat4_continuous hτ)
    have hkI : Integrable k := hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hk₀ (y : UnitTorus) : 0 ≤ k y := mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _)
    letI (f : Bool) : IsFiniteMeasure (physicalMarkedMixedRawDerivative τ true f) :=
      physicalMarkedMixedDensity_isFiniteMeasure k hkI hk₀ true f
    have hC : Continuous (W t) :=
      (compactRelativeMeasureSmoothing4_continuous_constant ht (physicalMarkedMixedRawDerivative τ true false)).add
        (compactRelativeMeasureSmoothing4_continuous_constant ht (physicalMarkedMixedRawDerivative τ true true))
    exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEq (u : ℝ) (hu : 0 < u) :
      physicalMarkedMixedSourceAtHeat P hu V J H = fun z => ∑ i : Fin 3,F u hu i z := by
    funext z
    simp only [physicalMarkedMixedSourceAtHeat,F,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,add_assoc]
    rfl
  have hTransport (i : Fin 3) : compactRelativeSmoothing4 1 d (F t ht i) = F (d+t) (add_pos hd ht) i := by
    fin_cases i
    · exact physicalMarkedMixedInsertion_resmooth P ht hd hM V J J V H hV hJ hJ hV hVb hJb hJb hVb 0 hS₀
    · exact physicalMarkedMixedInsertion_resmooth P ht hd hM V J V J H hV hJ hV hJ hVb hJb hVb hJb 0 hS₁
    · exact physicalMarkedMixedInsertion_resmooth P ht hd hM V J V V H hV hJ hV hV hVb hJb hVb hVb 1 hS₂
  have hFI : Integrable (physicalMarkedMixedSourceAtHeat P ht V J H) := by
    rw [hEq t ht]
    exact integrable_finset_sum _ (fun i _ => hI i)
  change compactRelativeSmoothing4 1 d (fun z => physicalMarkedMixedSourceAtHeat P ht V J H z-c*W t z) =
    fun z => physicalMarkedMixedSourceAtHeat P (add_pos hd ht) V J H z-c*W (d+t) z
  rw [compactRelativeSmoothing4_sub_const_mul hd hFI hW,hEq t ht,hEq (d+t) (add_pos hd ht),
    compactRelativeSmoothing4_finset_sum_integrable hd _ _ (fun i _ => hI i),
    show compactRelativeSmoothing4 1 d (W t) = W (d+t) from
      physicalMarkedMixedTreeFixedHeatDerivative_transport ht hd hτ true]
  simp_rw [hTransport]

end FixedMass
