import Critical.AnnulusRotation
import Critical.SamplingBorel

/-! Rotating a local Gaussian code while holding its exterior fixed. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


variable {B : Type} [MeasurableSpace B] (β : Measure B) [IsProbabilityMeasure β]
  [BorelSpace E] [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ]

def swirl (u : ℝ) (p : (B × E) × (E × ℝ)) : (B × E) × (E × ℝ) :=
  ((p.1.1,(spinPair u (p.1.2,p.2.1)).1),((spinPair u (p.1.2,p.2.1)).2,p.2.2))

private theorem ident {C : Type} [MeasurableSpace C] (ν : Measure C) :
    MeasurePreserving id ν ν := ⟨measurable_id,Measure.map_id⟩

def swirlTurn (h : ∀ u, MeasurePreserving (spinPair u) (μ.prod μ) (μ.prod μ)) :
    Turn (β.prod μ) (μ.prod coin) where
  mix := swirl
  joint := by
    have hh := spinPair_cont.measurable.comp
      ((measurable_fst.fst.snd.prodMk measurable_fst.snd.fst).prodMk measurable_snd :
        Measurable (fun p : ((B × E) × (E × ℝ)) × ℝ => ((p.1.1.2,p.1.2.1),p.2)))
    exact (measurable_fst.fst.fst.prodMk hh.fst).prodMk (hh.snd.prodMk measurable_fst.snd.snd)
  law u := by
    have h₃ := measurePreserving_prodAssoc μ μ coin
    have h₄ := measurePreserving_prodAssoc β μ (μ.prod coin)
    have h' := h₃.comp (((h u).prod (ident coin)).comp (MeasurePreserving.symm _ h₃))
    exact (MeasurePreserving.symm _ h₄).comp (((ident β).prod h').comp h₄)
  undo u := by
    refine .of_forall fun p => ?_
    unfold swirl
    dsimp only
    rw [spinPair_undo]

private theorem split_independent {A C Z : Type} [MeasurableSpace A] [MeasurableSpace C]
    [MeasurableSpace Z] {α : Measure A} {δ : Measure C} {ν : Measure Z} [IsFiniteMeasure ν]
    [IsProbabilityMeasure α] [IsProbabilityMeasure δ]
    {f : Z → A × C} (h : MeasurePreserving f ν (α.prod δ)) :
    IndepFun (fun z => (f z).1) (fun z => (f z).2) ν := by
  apply (indepFun_iff_map_prod_eq_prod_map_map h.measurable.fst.aemeasurable
      h.measurable.snd.aemeasurable).mpr
  change ν.map f = (ν.map (Prod.fst ∘ f)).prod (ν.map (Prod.snd ∘ f))
  rw [← Measure.map_map measurable_fst h.measurable,← Measure.map_map measurable_snd h.measurable,
    h.map_eq,Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,measure_univ,one_smul,one_smul]

theorem swirl_fresh (h : ∀ u, MeasurePreserving (spinPair u) (μ.prod μ) (μ.prod μ))
    {F : E → ℝ} (hf : Measurable F) :
    (swirlTurn β μ h).Fresh (fun x => F x.2) := by
  have hh : MeasurePreserving (fun p : (B × E) × (E × ℝ) => (p.1.2,p.1.1,p.2))
      ((β.prod μ).prod (μ.prod coin)) (μ.prod (β.prod (μ.prod coin))) :=
    (measurePreserving_prodAssoc μ β (μ.prod coin)).comp
      (Measure.measurePreserving_swap.prod (ident (μ.prod coin)))
  have hi := (split_independent hh).comp hf
    (show Measurable (fun x : B × (E × ℝ) => (x.1,-x.2.1)) from
      measurable_fst.prodMk measurable_snd.fst.neg)
  have he (p : (B × E) × (E × ℝ)) :
      ((swirlTurn β μ h).mix Turn.stop p).1 = (p.1.1,-p.2.1) := by
    simp [swirlTurn,swirl,Turn.stop,spinPair]
  unfold Turn.Fresh
  simp only [he]
  exact hi

end Critical.Tangent.Cylindrical

