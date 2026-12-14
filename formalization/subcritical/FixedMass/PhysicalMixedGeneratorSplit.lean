import FixedMass.PhysicalMixedDaughters

/-! Frozen physical generator split with different fields in the
surviving and inserted slots. In particular it applies when exactly
one of these fields is the response operator. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem mixedConnector_continuous (m : ℝ) {α τ : ℝ}
    (hα : α < 1/2) (hτ : 0 < τ) : Continuous (physicalResidualConnector m α τ) :=
  continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα hτ)))

set_option maxHeartbeats 2600000 in
theorem physicalMixedGeneratorSlot_eq_upward_add_binary {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α M : ℝ} (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2) (s : ℝ)
    (hM : 0 ≤ M) (U : I → Ω → UnitTorusOperator) (A B : Ω → UnitTorusOperator)
    (hU : ∀ j f, Measurable (fun ω => U j ω f))
    (hA : ∀ f, Measurable (fun ω => A ω f)) (hB : ∀ f, Measurable (fun ω => B ω f))
    (hUb : ∀ j ω, ‖U j ω‖ ≤ M) (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M)
    (i : I) (x : I × Bool → UnitTorus) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let H := physicalResidualConnector m α τ
    physicalHeatCumulant P ht (Function.update U i (fun ω => A ω*cutoffHeatLog m hr s*B ω)) x =
      endpointUpwardSource (physicalMixedUpwardDaughter P ht U A B i) H x +
        ∑ S ∈ (hierarchyRemaining i).powerset.attach,
          endpointBinarySource
            (physicalMixedBinaryDaughter P ht (fun j : {k : I // k ∈ S.1} => U j.1) A false)
            (physicalMixedBinaryDaughter P ht (fun j : {k : I // k ∈ hierarchyRemaining i \ S.1} => U j.1) B true)
            H (x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)) := by
  intro τ ht H
  let Z := UnitTorus × UnitTorus
  let X (j : I) (ω : Ω) := physicalHeatSmoothedKernel ht (U j ω) (x (j,false),x (j,true))
  let Y (ω : Ω) := physicalHeatSmoothedKernel ht
    (A ω*cutoffHeatLog m hr s*B ω) (x (i,false),x (i,true))
  let L (z : Z) (ω : Ω) := H (z.1-z.2)*physicalHeatSmoothedKernel ht (A ω) (x (i,false),z.1)
  let R (z : Z) (ω : Ω) := physicalHeatSmoothedKernel ht (B ω) (z.2,x (i,true))
  have hK (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω => V ω f)) (a b : UnitTorus) :
      Measurable (fun ω => physicalHeatSmoothedKernel ht (V ω) (a,b)) := by
    change Measurable ((fun z : (UnitTorus × UnitTorus) × Ω => physicalHeatSmoothedKernel ht (V z.2) z.1) ∘
      (fun ω : Ω => ((a,b),ω)))
    exact (measurable_physicalHeatKernelField ht V hV).comp (measurable_const.prodMk measurable_id)
  obtain ⟨K,hK₀,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  let C := K*M
  have hC : 0 ≤ C := mul_nonneg hK₀ hM
  have hKb (V : UnitTorusOperator) (hV : ‖V‖ ≤ M) (z : Z) :
      ‖physicalHeatSmoothedKernel ht V z‖ ≤ C :=
    (hKer _ _).trans (mul_le_mul_of_nonneg_left hV hK₀)
  have hHc : Continuous H := mixedConnector_continuous m hα' (cutoffTime_pos hr s)
  obtain ⟨D,hD⟩ := (isCompact_range hHc.norm).bddAbove
  have hHb (u : UnitTorus) : ‖H u‖ ≤ D := hD (mem_range_self u)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hHb 0)
  have hLeft : physicalHeatCumulant P ht (Function.update U i (fun ω => A ω*cutoffHeatLog m hr s*B ω)) x =
      uvOrderedCumulant P (Function.update X i Y) := by
    unfold physicalHeatCumulant
    congr 1
    funext j ω
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self,Y]
    · simp only [Function.update_of_ne hj,X]
  rw [hLeft,physicalCumulant_updated_cutoffHeatLog_contract P hr hα hα' s
    (add_nonneg hM hC : 0 ≤ M+C) X i A B (x (i,false)) (x (i,true))
    (fun j => hK (U j) (hU j) _ _) (fun j ω => (hKb (U j ω) (hUb j ω) _).trans (le_add_of_nonneg_left hM))
    hA hB (fun ω => (hAb ω).trans (le_add_of_nonneg_right hC))
    (fun ω => (hBb ω).trans (le_add_of_nonneg_right hC))]
  change (∫ z : Z,uvOrderedCumulant P (Function.update X i (L z*R z))) = _
  let F := physicalMixedUpwardDaughter P ht U A B i
  let F₁ (S : (hierarchyRemaining i).powerset) :=
    physicalMixedBinaryDaughter P ht (fun j : {k : I // k ∈ S.1} => U j.1) A false
  let F₂ (S : (hierarchyRemaining i).powerset) :=
    physicalMixedBinaryDaughter P ht (fun j : {k : I // k ∈ hierarchyRemaining i \ S.1} => U j.1) B true
  let Q (z : Z) := H (z.1-z.2)*F (insertUpwardEndpoints x z.1 z.2)
  let T (S : (hierarchyRemaining i).powerset) (z : Z) : ℂ :=
    let u := x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)
    F₁ S (unoptionEndpoints (u ∘ Sum.inl,z.1))*H (z.1-z.2)*F₂ S (unoptionEndpoints (u ∘ Sum.inr,z.2))
  have hSplit (z : Z) : uvOrderedCumulant P (Function.update X i (L z*R z)) =
      Q z + ∑ S ∈ (hierarchyRemaining i).powerset.attach,T S z := by
    rw [uvOrderedCumulant_update_mul_eq_split P X (L z) (R z) i (fun j => hK (U j) (hU j) _ _)
      (measurable_const.mul (hK A hA _ _)) (hK B hB _ _) (show 0 ≤ C+D*C by positivity)
      (fun j ω => (hKb (U j ω) (hUb j ω) _).trans (le_add_of_nonneg_right (by positivity)))
      (fun ω => by
        dsimp only [L]
        rw [norm_mul]
        exact (mul_le_mul (hHb _) (hKb (A ω) (hAb ω) _) (norm_nonneg _) hD₀).trans (le_add_of_nonneg_left hC))
      (fun ω => (hKb (B ω) (hBb ω) _).trans (le_add_of_nonneg_right (by positivity)))]
    unfold orderedCumulantSplitSource
    congr 1
    · dsimp only [L,Q,F]
      rw [twoRootOrderedCumulant_mul_left,physicalMixedUpwardDaughter_eq_twoRoot]
    · rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro S _
      dsimp only [T,F₁,F₂,L,R]
      rw [oneRootOrderedCumulant_mul_left]
      have hSL := physicalMixedBinaryDaughter_left_eq_oneRoot P ht U A i (Finset.mem_powerset.mp S.2) x z.1
      have hSR := physicalMixedBinaryDaughter_right_eq_oneRoot P ht U B i (Finset.mem_powerset.mp S.2) x z.2
      dsimp only [X]
      rw [← hSL,← hSR]
      simp only [Function.comp_assoc]
      ring
  have hQ : Continuous Q := by
    have hArg : Continuous (fun z : Z => insertUpwardEndpoints x z.1 z.2) :=
      continuous_unoptionEndpoints.comp
        ((continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
    exact (hHc.comp (continuous_fst.sub continuous_snd)).mul
      ((continuous_physicalMixedUpwardDaughter P ht hM U A B i hU hA hB hUb hAb hBb).comp hArg)
  have hT (S : (hierarchyRemaining i).powerset) : Continuous (T S) := by
    let u := x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)
    have hArg₁ : Continuous (fun z : Z => unoptionEndpoints (u ∘ Sum.inl,z.1)) :=
      continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_fst)
    have hArg₂ : Continuous (fun z : Z => unoptionEndpoints (u ∘ Sum.inr,z.2)) :=
      continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_snd)
    have hF₁ : Continuous (F₁ S) := continuous_physicalMixedBinaryDaughter P ht hM _ A false
      (fun j => hU j.1) hA (fun j => hUb j.1) hAb
    have hF₂ : Continuous (F₂ S) := continuous_physicalMixedBinaryDaughter P ht hM _ B true
      (fun j => hU j.1) hB (fun j => hUb j.1) hBb
    exact ((hF₁.comp hArg₁).mul (hHc.comp (continuous_fst.sub continuous_snd))).mul (hF₂.comp hArg₂)
  have hQi : Integrable Q := hQ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTi (S : (hierarchyRemaining i).powerset) : Integrable (T S) :=
    (hT S).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hSplit]
  rw [integral_add hQi (integrable_finset_sum _ (fun S _ => hTi S)),
    integral_finset_sum _ (fun S _ => hTi S)]
  rfl

end FixedMass
