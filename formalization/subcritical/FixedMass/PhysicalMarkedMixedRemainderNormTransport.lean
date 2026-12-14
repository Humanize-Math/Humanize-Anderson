import FixedMass.PhysicalMarkedMixedRemainderTransport
import FixedMass.PhysicalHeatCumulantContinuous

/-! Uniform normalized radius gain for the actual mixed remainder,
using the fixed-heat identity and the spatial continuity of its terms. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedNormTransportFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

set_option maxHeartbeats 1300000 in
theorem continuous_physicalMarkedMixedInsertion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V J A B : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hA : ∀ f, Measurable (fun ω => A ω f)) (hB : ∀ f, Measurable (fun ω => B ω f))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M)
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M) (i : Fin 2) :
    Continuous (physicalMarkedMixedInsertion P ht V J A B H i) := by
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
  have h := continuous_physicalHeatCumulant_of_operator_bound P ht (hM.trans hC) U hUm hUb
  have hArg : Continuous (fun z : Fin 3 → UnitTorus => Fin.cons 0 z ∘ coarseCovarianceOrder) := by
    apply continuous_pi
    intro j
    simp only [Function.comp_apply]
    cases coarseCovarianceOrder j using Fin.cases
    · exact continuous_const
    · exact continuous_apply _
  exact h.comp hArg

set_option maxHeartbeats 2000000 in
theorem exists_physicalMarkedMixedRemainder_scaleTransport {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {m r R M : ℝ}, ∀ (hr : 0 < r) (hrR : r < R), 0 ≤ M →
      ∀ (V J : Ω → UnitTorusOperator) (H : UnitTorusOperator),
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) →
      ∀ (b j : ℂ),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let hT := mul_pos hα (sq_pos_of_pos (hr.trans hrR))
      (∀ a x, physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => J ω*H*V ω))
        ((a+·) ∘ x) =
        physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => J ω*H*V ω)) x) →
      (∀ a x, physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => V ω*H*J ω))
        ((a+·) ∘ x) =
        physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => V ω*H*J ω)) x) →
      (∀ a x, physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 1 (fun ω => V ω*H*V ω))
        ((a+·) ∘ x) =
        physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 1 (fun ω => V ω*H*V ω)) x) →
      scaledCumulantNorm (-2) R (physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P hT V J H (r^2) b j) ≤
        C*(r/R)^2*scaledCumulantNorm (-2) r (physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J H (r^2) b j) := by
  obtain ⟨C,hC,h⟩ := scaledCumulantNorm_heatTransport (n := 3) (L := 1) hα
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r R M hr hrR hM V J H hV hJ hVb hJb b j ht hT hS₀ hS₁ hS₂
  let t := α*r^2
  let d := α*(R^2-r^2)
  let τ := r^2
  let E := physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J H τ b j
  have hτ : 0 < τ := sq_pos_of_pos hr
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  have hdt : d+t=α*R^2 := by dsimp only [d,t]; ring
  have h₀ := continuous_physicalMarkedMixedInsertion P ht hM V J J V H hV hJ hJ hV hVb hJb hJb hVb 0
  have h₁ := continuous_physicalMarkedMixedInsertion P ht hM V J V J H hV hJ hV hJ hVb hJb hVb hJb 0
  have h₂ := continuous_physicalMarkedMixedInsertion P ht hM V J V V H hV hJ hV hV hVb hJb hVb hVb 1
  have hI (i : Fin 3) : Integrable (![physicalMarkedMixedInsertion P ht V J J V H 0,
      physicalMarkedMixedInsertion P ht V J V J H 0,physicalMarkedMixedInsertion P ht V J V V H 1] i) := by
    fin_cases i
    · exact h₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTransport := physicalMarkedMixedRemainder_resmooth (m := m) P ht hd hτ hM V J H hV hJ hVb hJb b j hI hS₀ hS₁ hS₂
  have hW : Continuous (physicalMarkedMixedTreeFixedHeatDerivative true t τ) := by
    let k (y : UnitTorus) := 2*τ*compactTorusHeat4 1 τ y
    have hk : Continuous k := continuous_const.mul (uvCompactTorusHeat4_continuous hτ)
    have hkI : Integrable k := hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hk₀ (y : UnitTorus) : 0 ≤ k y := mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _)
    letI (f : Bool) : IsFiniteMeasure (physicalMarkedMixedRawDerivative τ true f) :=
      physicalMarkedMixedDensity_isFiniteMeasure k hkI hk₀ true f
    exact (compactRelativeMeasureSmoothing4_continuous_constant ht (physicalMarkedMixedRawDerivative τ true false)).add
      (compactRelativeMeasureSmoothing4_continuous_constant ht (physicalMarkedMixedRawDerivative τ true true))
  have hE : Continuous E := ((h₀.add h₁).add h₂).sub (continuous_const.mul hW)
  obtain ⟨B,hB⟩ := (isCompact_range hE.norm).bddAbove
  have hResmooth : compactRelativeSmoothing4 1 d E =
      physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P hT V J H τ b j := by
    have hTime {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u=v) :
        physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P hu V J H τ b j =
          physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P hv V J H τ b j := by
      subst v
      rfl
    exact hTransport.trans (hTime (add_pos hd ht) hT hdt)
  change scaledCumulantNorm (-2) R (physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P hT V J H τ b j) ≤
    C*(r/R)^2*scaledCumulantNorm (-2) r E
  rw [← hResmooth]
  have hRatio : (R/r)^(-2:ℤ) = (r/R)^2 := by rw [zpow_neg,zpow_ofNat,← inv_pow,inv_div]
  simpa only [hRatio] using h hr hrR (-2) E hE.measurable (fun z => hB (mem_range_self z))

end FixedMass
