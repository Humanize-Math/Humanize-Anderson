import FixedMass.ScreeningSupply
import FixedMass.DistributionLaw
import PAM4D.Main

/-! The auxiliary schedules preserve the original white-noise samples,
joint Gaussian laws, and weak convergence of observables of that noise. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped FixedMass Topology

noncomputable section

namespace PAM4D

theorem WhiteNoiseLaw.indepFun_evaluate_pullback {X Ω Ξ : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ν : Measure X} {P : Measure Ω} {Q : Measure Ξ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (W W' : WhiteNoiseLaw ν P)
    {f : Ξ → Ω} (hf : MeasurePreserving f Q P) {u v}
    (h : IndepFun (W.evaluate u) (W'.evaluate v) P) :
    IndepFun ((W.pullback hf).evaluate u) ((W'.pullback hf).evaluate v) Q := by
  have hu := W.measurable_evaluate u
  have hv := W'.measurable_evaluate v
  apply (indepFun_iff_map_prod_eq_prod_map_map (hu.comp hf.measurable).aemeasurable
    (hv.comp hf.measurable).aemeasurable).2
  change Q.map ((fun ω ↦ (W.evaluate u ω,W'.evaluate v ω)) ∘ f) =
    (Q.map (W.evaluate u ∘ f)).prod (Q.map (W'.evaluate v ∘ f))
  rw [← Measure.map_map (hu.prodMk hv) hf.measurable, ← Measure.map_map hu hf.measurable,
    ← Measure.map_map hv hf.measurable, hf.map_eq]
  exact (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).1 h

theorem convergesInLaw_pullback_iff {Ω Ξ ι E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ} {f : Ξ → Ω}
    (hf : MeasurePreserving f (Q : Measure Ξ) (P : Measure Ω)) (l : Filter ι)
    {X : ι → Ω → E} {Y : Ω → E} (hX : ∀ i, Measurable (X i)) (hY : Measurable Y) :
    ConvergesInLaw Q l (fun i ↦ (hX i).comp hf.measurable) (hY.comp hf.measurable) ↔
      ConvergesInLaw P l hX hY := by
  have hMap (Z : Ω → E) (hZ : Measurable Z) :
      Q.map (hZ.comp hf.measurable).aemeasurable = P.map hZ.aemeasurable := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Q : Measure Ξ).map (Z ∘ f) = (P : Measure Ω).map Z
    rw [← Measure.map_map hZ hf.measurable, hf.map_eq]
  unfold ConvergesInLaw
  rw [show (fun i ↦ Q.map ((hX i).comp hf.measurable).aemeasurable) =
    (fun i ↦ P.map (hX i).aemeasurable) from funext fun i ↦ hMap (X i) (hX i), hMap Y hY]

theorem whiteNoise_measurePreserving_prod_fst {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure Q] : MeasurePreserving Prod.fst (P.prod Q) P := by
  refine ⟨measurable_fst,?_⟩
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem whiteNoise_measurePreserving_prod_snd {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure P] [SFinite Q] : MeasurePreserving Prod.snd (P.prod Q) Q := by
  refine ⟨measurable_snd,?_⟩
  rw [Measure.map_snd_prod, measure_univ, one_smul]

theorem WhiteNoiseLaw.indepFun_evaluate_product {X Ω Ξ : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ν : Measure X} {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoiseLaw ν P) (V : WhiteNoiseLaw ν Q) (u v) :
    IndepFun ((W.pullback (whiteNoise_measurePreserving_prod_fst P Q)).evaluate u)
      ((V.pullback (whiteNoise_measurePreserving_prod_snd P Q)).evaluate v) (P.prod Q) := by
  let F := W.evaluate u
  let G := V.evaluate v
  have hF : Measurable F := W.measurable_evaluate u
  have hG : Measurable G := V.measurable_evaluate v
  apply (indepFun_iff_map_prod_eq_prod_map_map (hF.comp measurable_fst).aemeasurable
    (hG.comp measurable_snd).aemeasurable).2
  change (P.prod Q).map (Prod.map F G) = ((P.prod Q).map (F ∘ Prod.fst)).prod ((P.prod Q).map (G ∘ Prod.snd))
  rw [← Measure.map_prod_map _ _ hF hG, ← Measure.map_map hF measurable_fst, ← Measure.map_map hG measurable_snd,
    (whiteNoise_measurePreserving_prod_fst P Q).map_eq, (whiteNoise_measurePreserving_prod_snd P Q).map_eq]

end PAM4D

namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem measurePreserving_screeningSupply_original {I Ω : Type*} [MeasurableSpace Ω]
    {n : I → ℕ} (L : I → ℝ) (q : ∀ i, Fin (n i) → ScreeningRadius) (P : Measure Ω) :
    MeasurePreserving Prod.fst (P.prod (screeningSupply L q)) P := by
  refine ⟨measurable_fst,?_⟩
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem UnitTorusMollifier.ae_sample_pullback {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {f : Ξ → Ω}
    (hf : MeasurePreserving f Q P) {ε : ℝ} (hε : 0 < ε) :
    φ.sample (W.pullback hf) ε =ᵐ[Q] (φ.sample W ε ∘ f) := by
  let d := TopologicalSpace.denseSeq UnitTorus
  have h (n : ℕ) : ∀ᵐ ξ ∂Q, φ.sample (W.pullback hf) ε ξ (d n) = φ.sample W ε (f ξ) (d n) := by
    filter_upwards [φ.sample_ae (W.pullback hf) hε (d n),
      hf.quasiMeasurePreserving.ae (φ.sample_ae W hε (d n))] with ξ h₁ h₂
    exact h₁.trans h₂.symm
  filter_upwards [ae_all_iff.2 h] with ξ hξ
  exact ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer
    (φ.sample (W.pullback hf) ε ξ).continuous (φ.sample W ε (f ξ)).continuous (funext hξ))

end FixedMass
