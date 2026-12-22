import Critical.AnnulusFreeRegions

/-! Locality is unchanged on passing to versions. Complete the
observation spaces by the null sets of the full probability law,
so that a jointly chosen Wiener version keeps the support of each
fixed deterministic integrand. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Regions
open MeasureTheory Set

variable {X Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace E] (r : Regions X μ)

def completion (U : Set X) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ B, MeasurableSet[r.info U] B ∧ A =ᵐ[μ] B
  measurableSet_empty := ⟨∅,@MeasurableSet.empty Ω (r.info U),Filter.EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro A ⟨B,hB,he⟩
    refine ⟨Bᶜ,hB.compl,?_⟩
    filter_upwards [he] with z hz
    exact congrArg Not hz
  measurableSet_iUnion := by
    intro A h
    choose B hB he using h
    refine ⟨⋃ i, B i,MeasurableSet.iUnion hB,?_⟩
    filter_upwards [ae_all_iff.mpr he] with z hz
    apply propext
    change z ∈ (⋃ i, A i) ↔ z ∈ (⋃ i, B i)
    simp only [mem_iUnion]
    exact exists_congr fun i => iff_of_eq (hz i)

def completed : Regions X μ where
  info := r.completion
  mono := by
    intro U V huv A h
    obtain ⟨B,hB,he⟩ := h
    exact ⟨B,r.mono huv _ hB,he⟩
  sep := by
    intro U V huv A B ha hb
    obtain ⟨C,hC,hc⟩ := ha
    obtain ⟨D,hD,hd⟩ := hb
    have e : (A ∩ B : Set Ω) =ᵐ[μ] (C ∩ D : Set Ω) := by
      filter_upwards [hc,hd] with z hz ht
      exact congrArg₂ And hz ht
    rw [measure_congr e,measure_congr hc,measure_congr hd]
    exact r.sep huv C D hC hD

theorem version {U : Set X} {f g : Ω → E}
    (h : Measurable[r.info U] f) (he : g =ᵐ[μ] f) : Measurable[r.completed.info U] g := by
  intro A hA
  refine ⟨f ⁻¹' A,h hA,?_⟩
  filter_upwards [he] with z hz
  exact congrArg A hz

end Critical.Tangent.FreeSum.Regions
