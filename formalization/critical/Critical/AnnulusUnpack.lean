import Critical.AnnulusSwirl
import Critical.SamplingBorel
import FixedMass.ScreeningSupply

/-! Recovering the full noise from an observed block by conditional randomization. -/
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


theorem reconstruct {T : Type} [MeasurableSpace T] [AddGroup T] [MeasurableSingletonClass T] [MeasurableSub₂ T]
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P]
    {f : Ω → T} {μ : Measure T} (hf : MeasurePreserving f P μ) :
    ∃ g : T × ℝ → Ω, MeasurePreserving g (μ.prod coin) P ∧
      ∀ᵐ p ∂μ.prod coin, f (g p) = p.1 := by
  let d (z : Ω) := (f z,z)
  have hd : Measurable d := hf.measurable.prodMk measurable_id
  haveI : IsProbabilityMeasure (P.map d) := isProbabilityMeasure_map hd.aemeasurable
  obtain ⟨g,hg,h⟩ := sample_pair (P.map d)
  have hm : (P.map d).fst = μ := by
    rw [Measure.fst,Measure.map_map measurable_fst hd]
    exact hf.map_eq
  rw [hm] at h
  have he : MeasurePreserving (fun p => (p.1,g p)) (μ.prod coin) (P.map d) :=
    ⟨measurable_fst.prodMk hg,h⟩
  have hi : MeasurePreserving Prod.snd (P.map d) P :=
    ⟨measurable_snd,by rw [Measure.map_map measurable_snd hd]; exact Measure.map_id⟩
  refine ⟨g,hi.comp he,?_⟩
  have hh : ∀ᵐ p ∂P.map d, f p.2 = p.1 := by
    refine (ae_map_iff hd.aemeasurable
      (measurableSet_eq_fun (hf.measurable.comp measurable_snd) measurable_fst)).mpr ?_
    exact .of_forall fun _ => rfl
  exact he.quasiMeasurePreserving.ae hh

structure FreshNoise (ξ : Measure Ξ) (μ : Measure E) (J : Lp ℝ 2 ξ →L[ℝ] E) where
  W : WhiteNoiseLaw ξ (μ.prod coin)
  reads : ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ z ∂μ.prod coin,
    W.evaluate ((ℓ.comp J).adjoint 1) z = ℓ z.1
  rotate : ∀ u, MeasurePreserving (spinPair u) (μ.prod μ) (μ.prod μ)
  second : Integrable (fun z => ‖z‖^2) μ

variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem LinearNoise.freshNoise [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P]
    (d : LinearNoise W X J) (hi : MemLp X 2 P) :
    Nonempty (FreshNoise ξ (P.map X) J) := by
  obtain ⟨g,hg,he⟩ := reconstruct (show MeasurePreserving X P (P.map X) from ⟨d.measured,rfl⟩)
  refine ⟨W.pullback hg,?_,rotation d.measured
    (fun ℓ => ⟨_,d.functional hi ℓ⟩),?_⟩
  · intro ℓ
    filter_upwards [hg.quasiMeasurePreserving.ae (d.functional hi ℓ),he] with z hz ht
    exact hz.trans (congrArg ℓ ht)
  · exact (integrable_map_measure (measurable_id.norm.pow_const 2).aestronglyMeasurable
      d.measured.aemeasurable).mpr
      ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)

end Critical.Tangent.Cylindrical

