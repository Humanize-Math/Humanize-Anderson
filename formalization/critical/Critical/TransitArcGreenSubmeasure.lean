import Critical.AnnulusBallMoment
import Mathlib.MeasureTheory.Measure.Sub

noncomputable section
namespace Critical.Tangent.Even.Bound
open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 320000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ ν : Measure α} {p : ℕ} {f : α → V} {B C : ℝ}

/-- Lift a submeasure to the event that the extra coordinate is one.
The old local sigma algebra sees only the first coordinate. -/
theorem localized_submeasure [IsProbabilityMeasure μ] {D : MeasurableSpace α}
    (hd : D ≤ m₀) {κ H A : ℝ} (hν : ν ≤ μ) (hp : 2 ≤ p)
    (h : @Bound α V m₀ _ μ p f B)
    (h₂ : @Bound α V m₀ _ μ (2*p) f C) (hm : Measurable[D] (fun z => ‖f z‖))
    (h₀ : ∀ X, MeasurableSet[D] X →
      ν.real X ≤ Real.exp (-κ*A)*μ.real X + Real.exp (-H*A)) :
    @Bound α V m₀ _ ν p f ((2*Real.exp (-κ*A))^(1/(p:ℝ))*B +
      (Real.exp (-H*A)/Real.exp (-κ*A))^(1/(2*(p:ℝ)))*C) := by
  letI : MeasurableSpace α := m₀
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  let g (n : ℕ) (x : α) := (x,n)
  have hg (n : ℕ) : Measurable (g n) := measurable_id.prodMk measurable_const
  let π := (μ-ν).map (g 0) + ν.map (g 1)
  have hπ : MeasurePreserving Prod.fst π μ := by
    refine ⟨measurable_fst,?_⟩
    unfold π
    rw [Measure.map_add _ _ measurable_fst,Measure.map_map measurable_fst (hg 0),
      Measure.map_map measurable_fst (hg 1)]
    change (μ-ν).map id + ν.map id = μ
    rw [Measure.map_id,Measure.map_id,Measure.sub_add_cancel_of_le hν]
  letI : IsProbabilityMeasure π := ⟨by
    simpa only [Set.preimage_univ,measure_univ (μ:=μ)] using
      hπ.measure_preimage MeasurableSet.univ.nullMeasurableSet⟩
  let S := {z : α × ℕ | z.2 = 1}
  have hs : MeasurableSet S := measurable_snd (measurableSet_singleton (1:ℕ))
  have hd' : D.comap (@Prod.fst α ℕ) ≤ (inferInstance : MeasurableSpace (α × ℕ)) :=
    measurable_iff_comap_le.mp (measurable_fst.mono le_rfl hd)
  have hm' : Measurable[D.comap (@Prod.fst α ℕ)] (fun x => ‖f x.1‖) :=
    hm.comp (comap_measurable _)
  have hh : ∀ T, MeasurableSet[D.comap (@Prod.fst α ℕ)] T →
      π.real (S ∩ T) ≤ Real.exp (-κ*A)*π.real T + Real.exp (-H*A) := by
    rintro _ ⟨T,hT,rfl⟩
    have ht := hd _ hT
    rw [hπ.measureReal_preimage ht.nullMeasurableSet]
    have he : π (S ∩ Prod.fst ⁻¹' T) = ν T := by
      have hmS := hs.inter (measurable_fst ht)
      unfold π
      rw [Measure.add_apply,Measure.map_apply (hg 0) hmS,Measure.map_apply (hg 1) hmS]
      simp [S,g,Set.preimage_inter]
      rfl
    rw [Measure.real,he]
    exact h₀ T hT
  have hb := localized hd' hs hp (h.lift _ hπ) (h₂.lift _ hπ) hm' hh
  have hle : ν.map (g 1) ≤ π := by
    intro T
    unfold π
    rw [Measure.add_apply]
    exact le_add_self
  have hb' := (hb.mono_measure hle).lift (g 1) (show MeasurePreserving (g 1) ν
    (ν.map (g 1)) from ⟨hg 1,rfl⟩)
  have heq : (fun x => S.indicator (fun z => f z.1) (g 1 x)) = f := by
    funext x
    rw [Set.indicator_of_mem (show g 1 x ∈ S from rfl)]
  rwa [heq] at hb'

end Critical.Tangent.Even.Bound
