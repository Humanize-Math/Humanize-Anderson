import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Conditional expectations on two matched records can be compared on the
joining. The records need only have the same events modulo null sets. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {X Y E : Type*} {m k : MeasurableSpace X} {r : MeasurableSpace Y}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {ν : Measure Y}

def represented (ν : Measure Y) (f : Y → X) (m : MeasurableSpace X) : MeasurableSpace Y where
  MeasurableSet' A := ∃ B, MeasurableSet[m] B ∧ A =ᵐ[ν] f ⁻¹' B
  measurableSet_empty := ⟨∅, @MeasurableSet.empty X m,Filter.EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro A ⟨B,hB,he⟩
    refine ⟨Bᶜ,hB.compl,?_⟩
    filter_upwards [he] with z hz
    exact congrArg Not hz
  measurableSet_iUnion := by
    intro A h
    choose B hB he using h
    refine ⟨⋃ i,B i,MeasurableSet.iUnion hB,?_⟩
    filter_upwards [ae_all_iff.mpr he] with z hz
    apply propext
    change z ∈ (⋃ i,A i) ↔ f z ∈ ⋃ i,B i
    simp only [mem_iUnion]
    exact exists_congr fun i => iff_of_eq (hz i)

omit mX in
theorem represents (ν : Measure Y) (f : Y → X) (m : MeasurableSpace X) :
    m.comap f ≤ represented ν f m := by
  rintro A ⟨B,hB,rfl⟩
  exact ⟨B,hB,Filter.EventuallyEq.rfl⟩

theorem represented_cond [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : m ≤ mX) (hk : r ≤ mY)
    {f : Y → X} (hf : MeasurePreserving f ν μ)
    (hl : m.comap f ≤ r) (hu : r ≤ represented ν f m)
    {F : X → E} (hF : Integrable F μ) :
    (μ[F|m] ∘ f) =ᵐ[ν] ν[F ∘ f|r] := by
  have hh : Integrable μ[F|m] μ := integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq hk
    ((hf.integrable_comp hF.aestronglyMeasurable).mpr hF)
    (fun _ _ _ => ((hf.integrable_comp hh.aestronglyMeasurable).mpr hh).integrableOn) ?_
    ((stronglyMeasurable_condExp.comp_measurable (Measurable.of_comap_le hl)).aestronglyMeasurable)
  intro A hA _
  obtain ⟨B,hB,he⟩ := hu _ hA
  have hi {G : X → E} (hG : Integrable G μ) :
      ∫ y in A, (G ∘ f) y ∂ν = ∫ x in B, G x ∂μ := by
    rw [Measure.restrict_congr_set he]
    have hp := setIntegral_map (hm _ hB)
      (show AEStronglyMeasurable G (ν.map f) by rw [hf.map_eq];exact hG.1)
      hf.measurable.aemeasurable
    rw [hf.map_eq] at hp
    exact hp.symm
  rw [hi hh,hi hF,setIntegral_condExp hm hF hB]

theorem matched_cond [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : m ≤ mX) (hk : k ≤ mX) {f g : Y → X}
    (hf : MeasurePreserving f ν μ) (hg : MeasurePreserving g ν μ)
    (hl : m.comap f ≤ represented ν g k)
    (hr : k.comap g ≤ represented ν f m)
    {F G : X → E} (hF : Integrable F μ) (hG : Integrable G μ)
    (he : (F ∘ f) =ᵐ[ν] G ∘ g) :
    (μ[F|m] ∘ f) =ᵐ[ν] μ[G|k] ∘ g := by
  have ht : m.comap f ⊔ k.comap g ≤ mY :=
    sup_le ((MeasurableSpace.comap_mono hm).trans hf.measurable.comap_le)
      ((MeasurableSpace.comap_mono hk).trans hg.measurable.comap_le)
  exact (represented_cond hm ht hf le_sup_left (sup_le (represents _ _ _) hr) hF).trans
    ((condExp_congr_ae he).trans
      (represented_cond hk ht hg le_sup_right (sup_le hl (represents _ _ _)) hG).symm)

end Critical.Tangent.FreeSum
