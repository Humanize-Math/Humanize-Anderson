import FixedMass.PhysicalThirdDefectCrudeNorm

/-! Observation at a later heat radius preserves the initial third
remainder's two-power decay. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalThirdDefectInitialEnvelopeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalThirdTree_initialClock_norm_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r₀ : ℝ} (hr₀ : 0 < r₀) {T : ℝ}, 0 ≤ T →
      ordinaryCumulantNorm 3 (Real.exp T*r₀) (physicalThirdTreeAtHeat (α*cutoffTime r₀ T) (cutoffTime r₀ 0)) ≤
        C*Real.exp (-2*T) := by
  obtain ⟨A,hA,hAt⟩ := exists_physicalThirdTree_atRadii_norm_le hα
  obtain ⟨B,hB,hClock⟩ := exists_physicalThirdTree_clockBounds hα
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro r₀ hr₀ T hT
  rcases hT.eq_or_lt with he | hLt
  · subst T
    simpa only [Real.exp_zero,one_mul,cutoffTime,mul_zero,mul_one] using
      (hAt hr₀ le_rfl).trans (le_max_left A B)
  · have hTree := hClock hr₀ hLt
    have hR : 0 < Real.exp T*r₀ := mul_pos (Real.exp_pos _) hr₀
    have hDerivative : 0 ≤ ordinaryCumulantNorm 3 (Real.exp T*r₀)
        (physicalThirdTreeDerivativeAtHeat (α*cutoffTime r₀ T) (cutoffTime r₀ 0)) :=
      scaledCumulantNorm_nonneg hR (4-2*(3:ℤ)) _
    refine (le_add_of_nonneg_right hDerivative).trans (hTree.trans ?_)
    simpa only [sub_zero] using mul_le_mul_of_nonneg_right (le_max_right A B) (Real.exp_nonneg (-2*T))

set_option maxHeartbeats 1300000 in
theorem exists_physicalThirdDefect_initialEnvelope_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {r₀ T M : ℝ} (hr₀ : 0 < r₀) (hT : 0 ≤ T) (hM : 0 ≤ M) (V : Ω → UnitTorusOperator)
      (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hVb : ∀ ω, ‖V ω‖ ≤ M),
      let R := Real.exp T*r₀
      let ht := mul_pos hα (cutoffTime_pos hr₀ T)
      let F := physicalRelativeCumulant P ht (fun _ : Fin 3 ↦ V) taggedThirdCompleteEndpointOrder4.symm
      let b := physicalArityFullMass P ht V 2
      let W := physicalThirdTreeAtHeat (α*cutoffTime r₀ T) (cutoffTime r₀ 0)
      (∀ a x, physicalHeatCumulant P ht (fun _ : Fin 3 ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : Fin 3 ↦ V) x) →
      ∀ K : ℝ, 0 ≤ K → physicalArityProfile P ht V R 8 3 ≤ ENNReal.ofReal (K*Real.exp (-2*T)) →
      ordinaryCumulantNorm 3 R (fun z ↦ F z-(b^2)*W z) ≤ (K+C*‖b‖^2)*Real.exp (-2*T) := by
  obtain ⟨C,hC,hTree⟩ := exists_physicalThirdTree_initialClock_norm_le hα
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ r₀ T M hr₀ hT hM V hV hVb R ht F b W hSta K hK₀ hK
  have hR : 0 < R := mul_pos (Real.exp_pos _) hr₀
  let e := taggedThirdCompleteEndpointOrder4.symm
  have hWt := integrable_weighted_physicalRelativeCumulant_of_operator_bound P ht hR hM
    (fun _ : Fin 3 ↦ V) (fun _ ↦ hV) (fun _ ↦ hVb) e
  have hF : Integrable F := by
    obtain ⟨hF,A,hA⟩ := physicalRelativeCumulant_measurable_bounded P ht hM
      (fun _ : Fin 3 ↦ V) e (fun _ ↦ hV) (fun _ ↦ hVb)
    exact (integrable_const A).mono' hF.aestronglyMeasurable (.of_forall hA)
  have hN : ENNReal.ofReal (ordinaryCumulantNorm 3 R F) ≤ ENNReal.ofReal (K*Real.exp (-2*T)) := by
    dsimp only [physicalArityProfile] at hK
    rwa [physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq P ht hR 3
      (fun _ : Fin 3 ↦ V) e (fun _ ↦ hV) hSta hWt] at hK
  have hNF : ordinaryCumulantNorm 3 R F ≤ K*Real.exp (-2*T) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK₀ (Real.exp_nonneg _))).mp hN
  have hW : Integrable W := (integrable_physicalThirdTree_clock hr₀ ht 0).1
  have hTri := scaledCumulantNorm_add_le hR (4-2*(3:ℤ)) hF (hW.const_mul (-(b^2)))
  change ordinaryCumulantNorm 3 R (fun z ↦ F z+ (-(b^2))*W z) ≤
    ordinaryCumulantNorm 3 R F+ordinaryCumulantNorm 3 R (fun z ↦ (-(b^2))*W z) at hTri
  have hMul : ordinaryCumulantNorm 3 R (fun z ↦ (-(b^2))*W z) =
      ‖b‖^2*ordinaryCumulantNorm 3 R W := by
    rw [ordinaryCumulantNorm,scaledCumulantNorm_const_mul,norm_neg,norm_pow]
    rfl
  rw [hMul] at hTri
  simp only [neg_mul,← sub_eq_add_neg] at hTri
  calc
    _ ≤ ordinaryCumulantNorm 3 R F+‖b‖^2*ordinaryCumulantNorm 3 R W := hTri
    _ ≤ K*Real.exp (-2*T)+‖b‖^2*(C*Real.exp (-2*T)) :=
      add_le_add hNF (mul_le_mul_of_nonneg_left (hTree hr₀ hT) (sq_nonneg ‖b‖))
    _ = _ := by ring

end FixedMass
