import Critical.SamplingPair

/-! Lift a measure preserving map on a statistic to a coupling of
the source with itself. No measurable action on the source is assumed. -/
noncomputable section
namespace Critical.Sampling
open MeasureTheory
set_option maxHeartbeats 370000

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]

theorem couple {T : X → Y} {g : Y → Y}
    (ht : Measurable T) (hg : MeasurePreserving g (μ.map T) (μ.map T))
    (hgraph : MeasurableSet {z : Y × X | z.1 = T z.2}) :
    ∃ π : Measure (X × X), π.map Prod.fst = μ ∧ π.map Prod.snd = μ ∧
      ∀ᵐ z ∂π, g (T z.1) = T z.2 := by
  let e (x : X) := (T x,x)
  let ρ := μ.map e
  have he : Measurable e := ht.prodMk measurable_id
  have h₁ : ρ.fst = μ.map T := by
    unfold ρ
    rw [Measure.fst,Measure.map_map measurable_fst he]
    rfl
  have h₂ : ρ.map Prod.snd = μ := by
    exact (Measure.map_map measurable_snd he).trans (Measure.map_id (μ := μ))
  obtain ⟨f,hf,hl⟩ := sample_pair ρ
  let k := g ∘ T
  have hk : Measurable k := hg.measurable.comp ht
  have h₃ : μ.map k = ρ.fst :=
    (Measure.map_map hg.measurable ht).symm.trans (hg.map_eq.trans h₁.symm)
  let u := fun z : X × ℝ => (k z.1,z.2)
  let v := fun z : Y × ℝ => (z.1,f z)
  have hu : Measurable u := (hk.comp measurable_fst).prodMk measurable_snd
  have hv : Measurable v := measurable_fst.prodMk hf
  have hw : (μ.prod coin).map (v ∘ u) = ρ := by
    rw [← Measure.map_map hv hu,show (μ.prod coin).map u = _ from left μ coin hk,h₃]
    exact hl
  let p := fun z : X × ℝ => (z.1,f (u z))
  have hp : Measurable p := measurable_fst.prodMk (hf.comp hu)
  refine ⟨(μ.prod coin).map p,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hp]
    change (μ.prod coin).map Prod.fst = μ
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  · refine Eq.trans ?_ h₂
    rw [Measure.map_map measurable_snd hp,← hw,Measure.map_map measurable_snd (hv.comp hu)]
    rfl
  · have ho : ∀ᵐ z ∂ρ, z.1 = T z.2 :=
      (ae_map_iff he.aemeasurable hgraph).mpr (.of_forall fun _ => rfl)
    rw [← hw] at ho
    have hr : MeasurableSet {z : X × X | g (T z.1) = T z.2} :=
      hgraph.preimage ((hk.comp measurable_fst).prodMk measurable_snd)
    exact (ae_map_iff hp.aemeasurable hr).mpr ((ae_map_iff (hv.comp hu).aemeasurable hgraph).mp ho)

end Critical.Sampling
