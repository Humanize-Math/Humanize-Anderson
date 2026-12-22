import Mathlib.MeasureTheory.Measure.Prod

/-! Explicit product maps used to interleave the displaced
coordinate with the independent auxiliary white noises. -/
noncomputable section
namespace Critical.Sampling
open MeasureTheory
variable {A B C D E F : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F]
  (μ : Measure A) (ν : Measure B) (κ : Measure C) (ρ : Measure D)
  [SFinite μ] [SFinite ν] [SFinite κ] [SFinite ρ]

theorem left {f : A → C} (hf : Measurable f) :
    (μ.prod ν).map (fun z => (f z.1,z.2)) = (μ.map f).prod ν := by
  simpa only [Measure.map_id] using (Measure.map_prod_map μ ν hf measurable_id).symm

theorem right {f : B → C} (hf : Measurable f) :
    (μ.prod ν).map (fun z => (z.1,f z.2)) = μ.prod (ν.map f) := by
  simpa only [Measure.map_id] using (Measure.map_prod_map μ ν measurable_id hf).symm

theorem group {f : B × C → D} (hf : Measurable f) :
    ((μ.prod ν).prod κ).map (fun z => (z.1.1,f (z.1.2,z.2))) = μ.prod ((ν.prod κ).map f) := by
  erw [← right μ (ν.prod κ) hf,← Measure.prodAssoc_prod,
    Measure.map_map (measurable_fst.prodMk (hf.comp measurable_snd)) MeasurableEquiv.prodAssoc.measurable]
  rfl

theorem mix_three {f : A × C → E} {g : E × B → F} (hf : Measurable f) (hg : Measurable g) :
    ((μ.prod ν).prod κ).map (fun z => g (f (z.1.1,z.2),z.1.2)) =
      (((μ.prod κ).map f).prod ν).map g := by
  have hh : ((μ.prod ν).prod κ).map (fun z => (z.1.1,(z.2,z.1.2))) = μ.prod (κ.prod ν) :=
    (group μ ν κ measurable_swap).trans (congrArg (Measure.prod μ) Measure.prod_swap)
  have he : ((μ.prod κ).prod ν).map MeasurableEquiv.prodAssoc = μ.prod (κ.prod ν) :=
    Measure.prodAssoc_prod
  let k := fun z : A × C × B => g (f (z.1,z.2.1),z.2.2)
  have hk : Measurable k := hg.comp
    ((hf.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have h := congrArg (Measure.map k) (hh.trans he.symm)
  rw [Measure.map_map hk (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)),
    Measure.map_map hk MeasurableEquiv.prodAssoc.measurable] at h
  erw [← left _ _ hf,Measure.map_map hg ((hf.comp measurable_fst).prodMk measurable_snd)]
  exact h

theorem mix_four {f : B × D → E} {g : E × C → F} (hf : Measurable f) (hg : Measurable g) :
    (((μ.prod ν).prod κ).prod ρ).map
      (fun z => (z.1.1.1,g (f (z.1.1.2,z.2),z.1.2))) =
      μ.prod ((((ν.prod ρ).map f).prod κ).map g) := by
  let k := fun z : (B × C) × D => g (f (z.1.1,z.2),z.1.2)
  have hk : Measurable k := hg.comp
    ((hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  rw [← mix_three ν κ ρ hf hg,← group μ (ν.prod κ) ρ hk,← Measure.prodAssoc_prod,
    ← left _ _ MeasurableEquiv.prodAssoc.measurable]
  erw [Measure.map_map (measurable_fst.fst.prodMk (hk.comp
    (measurable_fst.snd.prodMk measurable_snd)))
    ((MeasurableEquiv.prodAssoc.measurable.comp measurable_fst).prodMk measurable_snd)]
  rfl

end Critical.Sampling
