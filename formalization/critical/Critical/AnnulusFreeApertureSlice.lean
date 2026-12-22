import Critical.AnnulusFreeApertureZero

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Set Filter Topology
set_option maxHeartbeats 480000

variable {Ω E X : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E]
    {F : Ω → E →L[ℝ] ℝ} {M : ℝ} {r : Regions X μ} {U : Set X}

omit [SecondCountableTopology E] in
private theorem truncated_integrals (hu : r.info U ≤ m₀)
    (hi : Integrable F μ) {A : Set Ω} (ha : MeasurableSet[r.info U] A)
    (u : E) (s : Set Ω) (hs : MeasurableSet[r.completed.info U] s) :
    let T := A.indicator (μ[F|r.info U] - F)
    Integrable (s.indicator (fun z => T z u)) μ ∧ ∫ z, s.indicator (fun z => T z u) z ∂μ = 0 := by
  intro T
  obtain ⟨B,hB,he⟩ := hs
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  let D := μ[F|r.info U]
  have hi' : Integrable D μ := integrable_condExp
  have hc := (hu _ (hB.inter ha))
  have hg := (hi'.sub hi).indicator hc
  have heq : s.indicator (fun z => T z u) =ᵐ[μ] L ∘ ((B ∩ A).indicator (D - F)) := by
    filter_upwards [he] with z hz
    have hab : z ∈ s ↔ z ∈ B := iff_of_eq hz
    by_cases h : z ∈ B <;> by_cases k : z ∈ A <;>
      simp [T,hab,h,k,L,D]
  refine ⟨(L.integrable_comp hg).congr heq.symm,?_⟩
  rw [integral_congr_ae heq]
  simp only [Function.comp_apply]
  rw [L.integral_comp_comm hg,integral_indicator hc]
  simp only [Pi.sub_apply]
  rw [integral_sub hi'.integrableOn hi.integrableOn]
  change L ((∫ z in B ∩ A, μ[F|r.info U] z ∂μ) - ∫ z in B ∩ A, F z ∂μ) = 0
  rw [setIntegral_condExp hu hi (hB.inter ha),sub_self,map_zero]

theorem restricted_projection (hu : r.info U ≤ m₀) (hi : Integrable F μ)
    (hM : ∀ᵐ z ∂μ, ‖F z‖ ≤ M) {c : ℝ} (hc : 0 ≤ c)
    {Y : Ω → E} (hm : StronglyMeasurable[r.completed.info U] Y)
    (hy : Integrable Y μ) :
    let D := μ[F|r.info U]
    let A := {z | ‖D z‖ ≤ c}
    ∫ z, A.indicator (D-F) z (Y z) ∂μ = 0 := by
  intro D A
  have ha : MeasurableSet[r.info U] A :=
    measurableSet_le stronglyMeasurable_condExp.norm.measurable measurable_const
  refine aperture_orthogonal (truncated_integrals hu hi ha) (C:=c+|M|) ?_ hm hy
  filter_upwards [hM] with z hz
  by_cases h : z ∈ A
  · rw [indicator_of_mem h,Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (show ‖D z‖ ≤ c from h)
      (hz.trans (le_abs_self _)))
  rw [indicator_of_not_mem h,norm_zero]
  positivity

end Critical.Tangent.FreeSum
