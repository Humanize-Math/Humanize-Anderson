import Critical.SamplingProd
import Critical.SamplingBorel

/-! Reconstruction of the joint distribution. The same Bernoulli
mask is carried through the randomization and every displacement. -/
noncomputable section
namespace Critical.Sampling
open MeasureTheory
variable {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure A) [SFinite μ] (ρ : Measure (X × X)) [IsFiniteMeasure ρ]

theorem pair :
    ∃ f : X × ℝ → X, Measurable f ∧
      ((μ.prod coin).prod ρ.fst).map (fun z => (z.1.1,z.2,f (z.2,z.1.2))) = μ.prod ρ := by
  obtain ⟨f,hf,he⟩ := sample_pair ρ
  let g := fun z : X × ℝ => (z.1,f z)
  have hg : Measurable g := measurable_fst.prodMk hf
  let k := fun z : ℝ × X => (z.2,f (z.2,z.1))
  have hk : Measurable k := hg.comp measurable_swap
  have hh : (coin.prod ρ.fst).map k = ρ := by
    change (coin.prod ρ.fst).map (g ∘ Prod.swap) = _
    rw [← Measure.map_map hg measurable_swap,Measure.prod_swap]
    exact he
  refine ⟨f,hf,?_⟩
  exact (group μ coin ρ.fst hk).trans (congrArg (Measure.prod μ) hh)

theorem sample {Y V D : Type} [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSpace D]
    (θ : Measure Y) (ξ : Measure V) (γ : Measure D) [SFinite θ] [SFinite ξ] [SFinite γ]
    {signal : Y × D → Y} {tape : Y × V → X}
    (hs : Measurable signal) (ht : Measurable tape)
    (he : (((θ.prod γ).map signal).prod ξ).map tape = ρ.fst) :
    ∃ g : X × ℝ → X, Measurable g ∧
      ((((μ.prod coin).prod θ).prod ξ).prod γ).map (fun z =>
        let y := tape (signal (z.1.1.2,z.2),z.1.2)
        (z.1.1.1.1,y,g (y,z.1.1.1.2))) = μ.prod ρ := by
  obtain ⟨g,hg,h⟩ := pair μ ρ
  let F := fun z : (A × ℝ) × X => (z.1.1,z.2,g (z.2,z.1.2))
  have hF : Measurable F := measurable_fst.fst.prodMk
    (measurable_snd.prodMk (hg.comp (measurable_snd.prodMk measurable_fst.snd)))
  have hh := mix_four (μ.prod coin) θ ξ γ hs ht
  rw [he] at hh
  have h₀ := (congrArg (Measure.map F) hh).trans h
  have hv : Measurable (fun z : (((A × ℝ) × Y) × V) × D =>
      (z.1.1.1,tape (signal (z.1.1.2,z.2),z.1.2))) :=
    measurable_fst.fst.fst.prodMk (ht.comp
      ((hs.comp (measurable_fst.fst.snd.prodMk measurable_snd)).prodMk measurable_fst.snd))
  rw [Measure.map_map hF hv] at h₀
  exact ⟨g,hg,h₀⟩

end Critical.Sampling
