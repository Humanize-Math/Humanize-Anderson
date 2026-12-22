import Critical.TransitArcLegRebuild

noncomputable section
namespace Critical.LinearFlow.Meter
open TopologicalSpace Set MeasureTheory Filter Topology
set_option maxHeartbeats 230000

variable {α Ω ι G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def agreeEvents (μ : Measure Ω) (X Y : Ω → α) : MeasurableSpace α where
  MeasurableSet' S := ∀ᵐ z ∂μ, X z ∈ S ↔ Y z ∈ S
  measurableSet_empty := .of_forall fun _ => Iff.rfl
  measurableSet_compl S h := h.mono fun _ hz => not_congr hz
  measurableSet_iUnion f h := by
    filter_upwards [ae_all_iff.mpr h] with z hz
    simp only [mem_iUnion,hz]

variable {X Y : Ω → ι → ℝ} {S : Set (ι → ℝ)}

theorem event_of_coordinates (h : ∀ i, ∀ᵐ z ∂μ, X z i = Y z i)
    (hs : MeasurableSet S) : ∀ᵐ z ∂μ, X z ∈ S ↔ Y z ∈ S := by
  have he : (inferInstance : MeasurableSpace (ι → ℝ)) ≤ agreeEvents μ X Y := by
    refine iSup_le fun i => ?_
    rintro _ ⟨U,_,rfl⟩
    filter_upwards [h i] with z hz
    exact show X z i ∈ U ↔ Y z i ∈ U by rw [hz]
  exact he S hs

theorem strong_of_coordinates [TopologicalSpace G] [T2Space G] [Nonempty G]
    (h : ∀ i, ∀ᵐ z ∂μ, X z i = Y z i) {F : (ι → ℝ) → G} (hf : StronglyMeasurable F) :
    ∀ᵐ z ∂μ, F (X z) = F (Y z) := by
  classical
  induction F, hf using StronglyMeasurable.induction' with
  | const _ => exact .of_forall fun _ => rfl
  | @pcw f g s hf hg hs ih ig =>
    filter_upwards [event_of_coordinates h hs,ih,ig] with z he h₁ h₂
    simp only [Set.piecewise,he,h₁,h₂]
  | @lim f g hf _ ih hg =>
    filter_upwards [ae_all_iff.mpr ih] with z hz
    exact tendsto_nhds_unique ((hg (X z)).congr' (.of_forall hz)) (hg (Y z))

end Critical.LinearFlow.Meter
