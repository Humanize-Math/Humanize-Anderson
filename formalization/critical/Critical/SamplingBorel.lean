import Critical.SamplingReal

/-! A sampler for the actual conditional law of the reference tape.
Only the source is held fixed along the conditioning fibre. -/
noncomputable section
namespace Critical.Sampling
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
set_option maxHeartbeats 370000

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]

theorem randomization (K : Kernel X Y) [IsMarkovKernel K] :
    ∃ f : X × ℝ → Y, Measurable f ∧ ∀ x, coin.map (fun u => f (x,u)) = K x := by
  let e := embeddingReal Y
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  let g := Function.extend e id (fun _ => Classical.arbitrary Y)
  have hg : Measurable g := he.measurable_extend measurable_id measurable_const
  have hs : g ∘ e = id := funext fun y => he.injective.extend_apply id (fun _ => Classical.arbitrary Y) y
  let D := K.map e
  haveI : IsMarkovKernel D := Kernel.IsMarkovKernel.map K he.measurable
  refine ⟨fun z => g (quantile (D z.1) z.2),hg.comp (measurable_quantile D),?_⟩
  intro x
  have hm : Measurable (quantile (D x)) :=
    (measurable_quantile D).comp (measurable_const.prodMk measurable_id)
  change coin.map (g ∘ quantile (D x)) = _
  rw [← Measure.map_map hg hm,quantile_law]
  unfold D
  rw [Kernel.map_apply _ he.measurable,Measure.map_map hg he.measurable,hs,Measure.map_id]

theorem sample_pair (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] :
    ∃ f : X × ℝ → Y, Measurable f ∧
      (ρ.fst.prod coin).map (fun z => (z.1,f z)) = ρ := by
  obtain ⟨f,hf,hl⟩ := randomization ρ.condKernel
  refine ⟨f,hf,?_⟩
  refine Eq.trans ?_ (ρ.disintegrate ρ.condKernel)
  ext S hS
  have hm := measurable_fst.prodMk hf
  rw [Measure.map_apply hm hS,Measure.prod_apply (hS.preimage hm),Measure.compProd_apply hS]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun u => f (x,u)) := hf.comp measurable_prodMk_left
  have hy : MeasurableSet (Prod.mk x ⁻¹' S) := hS.preimage measurable_prodMk_left
  rw [← hl x,Measure.map_apply hx hy]
  rfl

end Critical.Sampling
