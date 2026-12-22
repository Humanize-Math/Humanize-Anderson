import Critical.TangentSlotTwin

/-! A local approximation on a measurable part of the sample space.
For each saved input, intersect all admissible error intervals in the
conditional law. This avoids paying for the complement of the part. -/
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {S : Set α} {hm : m ≤ m₀}

theorem saved_positive (μ : Measure α) [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {T : Set α} (ht : MeasurableSet T) :
    ∀ᵐ z ∂μ, z ∈ T → 0 < condExpKernel μ m z T := by
  let U : Set α := {z | condExpKernel μ m z T = 0}
  have hu : MeasurableSet[m] U := (measurable_condExpKernel ht) (measurableSet_singleton _)
  have he : law μ hm (U ×ˢ T) = 0 := by
    have hu' : MeasurableSet U := hm U hu
    rw [law,Measure.compProd_apply (hu'.prod ht)]
    refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans (lintegral_zero)
    filter_upwards with z
    by_cases hz : z ∈ U
    · rw [show Prod.mk z ⁻¹' (U ×ˢ T) = T by ext; simp [hz]]
      exact hz
    rw [show Prod.mk z ⁻¹' (U ×ˢ T) = ∅ by ext; simp [hz],measure_empty]
  rw [diagonal μ hm (hu.prod ht)] at he
  have h' : ∀ᵐ z ∂μ, ¬(z ∈ U ∧ z ∈ T) := ae_iff.mpr (by simp only [not_not]; exact he)
  filter_upwards [h'] with z hz ht'
  exact pos_iff_ne_zero.mpr (fun h => hz ⟨h,ht'⟩)

theorem real_interval (hs : MeasurableSet S) {X E : α → ℝ}
    (hx : Measurable X) (he : Measurable E)
    (h : ∀ᵐ z ∂law μ hm, z.1 ∈ S → z.2 ∈ S → X z.2 - E z.2 ≤ X z.1 + E z.1) :
    ∃ Y : α → ℝ, Measurable[m] Y ∧ ∀ᵐ z ∂μ, z ∈ S → |X z - Y z| ≤ E z := by
  let T (q : ℚ) : Set α := S ∩ {z | (q:ℝ) < X z - E z}
  have ht (q : ℚ) : MeasurableSet (T q) :=
    hs.inter (measurableSet_lt measurable_const (hx.sub he))
  let V (q : ℚ) (z : α) : EReal :=
    if 0 < condExpKernel μ m z (T q) then ((q:ℝ):EReal) else ⊥
  let Y (z : α) := ⨆ q : ℚ, V q z
  have hy : Measurable[m] Y := by
    refine Measurable.iSup fun q => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_const (measurable_condExpKernel (ht q))
  refine ⟨_,hy.ereal_toReal,?_⟩
  have hp := ae_all_iff.mpr fun q => saved_positive μ hm (ht q)
  unfold law at h
  filter_upwards [hp,Measure.ae_ae_of_ae_compProd h] with z hz hw hzs
  have hu : Y z ≤ ((X z + E z:ℝ):EReal) := by
    refine iSup_le fun q => ?_
    unfold V
    split
    · rename_i hq
      refine EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h' => ?_)
      apply hq.ne'
      suffices h0 : ∀ᵐ y ∂(kernel μ hm z), y ∉ T q by
        rw [ae_iff] at h0
        simp only [not_not,Set.setOf_mem_eq] at h0
        exact h0
      filter_upwards [hw] with y hy hyt
      exact not_le_of_gt hyt.2 ((hy hzs hyt.1).trans h'.le)
    exact bot_le
  have hv : Y z ≠ ⊤ := (hu.trans_lt (EReal.coe_lt_top _)).ne
  have hl : X z - E z ≤ (Y z).toReal := by
    refine le_of_not_gt fun h' => ?_
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h'
    have hq'' : ((q:ℝ):EReal) ≤ Y z := by
      have hq₀ : V q z ≤ Y z := le_iSup (V · z) q
      rwa [show V q z = ((q:ℝ):EReal) from if_pos (hz q ⟨hzs,hq'⟩)] at hq₀
    exact not_le_of_gt hq (EReal.coe_le_coe_iff.mp (hq''.trans (EReal.le_coe_toReal hv)))
  obtain ⟨q,hq⟩ := exists_rat_lt (X z - E z)
  have hn : Y z ≠ ⊥ := by
    have hv' : V q z ≤ Y z := le_iSup (V · z) q
    rw [show V q z = ((q:ℝ):EReal) from if_pos (hz q ⟨hzs,hq⟩)] at hv'
    exact ((EReal.bot_lt_coe _).trans_le hv').ne'
  have hu' := EReal.coe_le_coe_iff.mp ((EReal.coe_toReal_le hn).trans hu)
  exact abs_le.mpr ⟨by linarith only [hu'],by linarith only [hl]⟩

end Critical.Tangent.Even.Pieces.Twin
