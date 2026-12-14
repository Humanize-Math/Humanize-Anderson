import FixedMass.RegionalScreeningObservable
import FixedMass.ScreeningSupplyLaw

/-! Independence of the insertion-point rare observable from an
unmodified reference after replacing only the retained regional input. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance poissonReferenceResample_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

section Resample

variable {Ω A X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace X] [MeasurableSpace Y]

private theorem measurePreserving_replaceInside
    (P : Measure Ω) (μ : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (outside : Ω → X) (hOutside : Measurable outside) :
    MeasurePreserving (fun p : Ω × A ↦ (p.2,outside p.1)) (P.prod μ) (μ.prod (P.map outside)) := by
  have hMap : Measurable (Prod.map outside (id : A → A)) := hOutside.prodMap measurable_id
  letI : IsProbabilityMeasure (P.map outside) := isProbabilityMeasure_map hOutside.aemeasurable
  refine ⟨measurable_snd.prodMk (hOutside.comp measurable_fst),?_⟩
  change (P.prod μ).map (Prod.swap ∘ Prod.map outside (id : A → A)) = _
  rw [← Measure.map_map measurable_swap hMap,← Measure.map_prod_map _ _ hOutside measurable_id,
    Measure.map_id,(Measure.measurePreserving_swap (μ := P.map outside) (ν := μ)).map_eq]

private theorem indepFun_replaceInside_of_ae_const
    (P : Measure Ω) (μ : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (outside : Ω → X) (hOutside : Measurable outside) (F : A × X → ℝ)
    (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ 1) (Z : Ω → Y) (hZ : Measurable Z)
    (hConst : ∀ᵐ a ∂μ, ∀ᵐ b ∂P.map outside, ∀ᵐ b' ∂P.map outside, F (a,b) = F (a,b')) :
    IndepFun (fun p : Ω × A ↦ F (p.2,outside p.1)) (fun p : Ω × A ↦ Z p.1) (P.prod μ) := by
  let ν := P.map outside
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hOutside.aemeasurable
  let J := regionalProductAverage ν F
  have hJM : Measurable J := measurable_regionalProductAverage F hF
  have hInt : Integrable F (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable (ae_of_all _ hB)
  have hNear : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, ∀ᵐ b' ∂ν, |F (a,b)-F (a,b')| ≤ 0 :=
    hConst.mono fun a ha ↦ ha.mono fun b hb ↦ hb.mono fun _ eq ↦ by simp only [eq,sub_self,abs_zero,le_refl]
  have hEq : F =ᵐ[μ.prod ν] J ∘ Prod.fst := by
    filter_upwards [ae_abs_sub_regionalProductAverage_le F hF hInt 0 hNear] with p hp
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hp)
  have hLaw := measurePreserving_replaceInside P μ outside hOutside
  have hEq' : (fun p : Ω × A ↦ F (p.2,outside p.1)) =ᵐ[P.prod μ] (fun p ↦ J p.2) :=
    hLaw.quasiMeasurePreserving.ae hEq
  have hInd : IndepFun (fun p : Ω × A ↦ Z p.1) (fun p : Ω × A ↦ J p.2) (P.prod μ) := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (hZ.comp measurable_fst).aemeasurable
      (hJM.comp measurable_snd).aemeasurable).2
    change (P.prod μ).map (Prod.map Z J) =
      ((P.prod μ).map (Z ∘ Prod.fst)).prod ((P.prod μ).map (J ∘ Prod.snd))
    rw [← Measure.map_prod_map _ _ hZ hJM,← Measure.map_map hZ measurable_fst,
      ← Measure.map_map hJM measurable_snd,(whiteNoise_measurePreserving_prod_fst P μ).map_eq,
      (whiteNoise_measurePreserving_prod_snd P μ).map_eq]
  exact hInd.symm.congr hEq'.symm (EventuallyEq.refl _ _)

end Resample

set_option maxHeartbeats 850000 in
theorem indepFun_resampled_screeningRare_from_reference
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius) (stage : ScreeningRadius)
    (z : UnitTorus) {M : ℝ} (hReach : stage.width/2 + screeningScheduleInputReach q ≤ M)
    [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A)
    (hGauss : Metric.closedBall z (M + ε*φ.radius) ⊆ A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (hCandidates : ∀ i, Metric.closedBall z (stage.width/2 + screeningScheduleCentreReach q i) ⊆ C i)
    (Z : Ω × (Fin n → UnitTorusCandidate) → Y) (hZ : Measurable Z) :
    let μ := physicalScreeningProductLaw P L q
    let E := Metric.closedBall z M
    let inside := screeningRegionalInput φ W hε E A hA C
    let outside := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
    let U := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
    let D : Set ((Ω × (Fin n → UnitTorusCandidate)) × ScreeningRegionalInput n) :=
      {p | screeningEnergy m hm stage U (p.2,outside p.1) z < 5*stage.delta}
    IndepFun (D.indicator (fun _ ↦ (1 : ℝ))) (Z ∘ Prod.fst) (μ.prod (μ.map inside)) := by
  intro μ E inside outside U D
  let ν := μ.map inside
  have hIn : Measurable inside := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hOut : Measurable outside :=
    measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hIn.aemeasurable
  let T : Set (ScreeningRegionalInput n × ScreeningRegionalInput n) :=
    {p | screeningEnergy m hm stage U p z < 5*stage.delta}
  let F : ScreeningRegionalInput n × ScreeningRegionalInput n → ℝ := T.indicator (fun _ ↦ 1)
  have hFM : Measurable F := by
    let e (p : ScreeningRegionalInput n × ScreeningRegionalInput n) := (p,z)
    have he : Measurable e := measurable_id.prodMk measurable_const
    let E' (p : (ScreeningRegionalInput n × ScreeningRegionalInput n) × UnitTorus) :=
      screeningEnergy m hm stage U p.1 p.2
    have hE' : Measurable E' := measurable_screeningEnergy m hm stage U
    have hSet : MeasurableSet {p : ScreeningRegionalInput n × ScreeningRegionalInput n |
        (E' ∘ e) p < 5*stage.delta} := measurableSet_lt (hE'.comp he) measurable_const
    exact measurable_const.indicator hSet
  have hFB (p : ScreeningRegionalInput n × ScreeningRegionalInput n) : ‖F p‖ ≤ 1 := by
    simp only [F]
    by_cases h : p ∈ T
    · rw [indicator_of_mem h,norm_one]
    · rw [indicator_of_not_mem h,norm_zero]
      exact zero_le_one
  have hAgreement := physicalRegionalScreeningReconstruction_eq_on_ball φ W m hm hB hε
    strength counterterm L q z hReach A hA hGauss C hC hCandidates
  have hOsc : ∀ᵐ a ∂ν, ∀ᵐ b ∂μ.map outside, ∀ᵐ b' ∂μ.map outside, F (a,b) = F (a,b') := by
    refine hAgreement.mono fun a ha ↦ ha.mono fun b hb ↦ hb.mono fun b' hab ↦ ?_
    have hEnergy := screeningEnergy_eq_of_agree m hm stage U U (a,b') (a,b) z hab
    have hMem : (a,b') ∈ T ↔ (a,b) ∈ T := by
      change screeningEnergy m hm stage U (a,b') z < 5*stage.delta ↔
        screeningEnergy m hm stage U (a,b) z < 5*stage.delta
      rw [hEnergy]
    by_cases h : (a,b) ∈ T
    · simp only [F,indicator_of_mem h,indicator_of_mem (hMem.mpr h)]
    · simp only [F,indicator_of_not_mem h,indicator_of_not_mem (hMem.not.mpr h)]
  have h := indepFun_replaceInside_of_ae_const μ ν outside hOut F hFM hFB Z hZ hOsc
  have hEq (p : (Ω × (Fin n → UnitTorusCandidate)) × ScreeningRegionalInput n) :
      F (p.2,outside p.1) = D.indicator (fun _ ↦ (1 : ℝ)) p := by
    have hMem : (p.2,outside p.1) ∈ T ↔ p ∈ D := Iff.rfl
    by_cases hD : p ∈ D
    · simp only [F,indicator_of_mem hD,indicator_of_mem (hMem.mpr hD)]
    · simp only [F,indicator_of_not_mem hD,indicator_of_not_mem (hMem.not.mpr hD)]
  exact h.congr (ae_of_all _ hEq) (EventuallyEq.refl _ _)

set_option maxHeartbeats 850000 in
theorem map_resampled_screeningEnergy_eq_original
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius) (stage : ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) (z : UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let inside := screeningRegionalInput φ W hε E A hA C
    let outside := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
    let U := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
    let V := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    (μ.prod (μ.map inside)).map (fun p ↦ screeningEnergy m hm stage U (p.2,outside p.1) z) =
      μ.map (fun p ↦ screeningEnergy m hm stage V p z) := by
  intro μ inside outside U V
  let ν := μ.map inside
  have hIn : Measurable inside := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hOut : Measurable outside :=
    measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hIn.aemeasurable
  let R (p : ScreeningRegionalInput n × ScreeningRegionalInput n) := screeningEnergy m hm stage U p z
  have hR : Measurable R := by
    let e (p : ScreeningRegionalInput n × ScreeningRegionalInput n) := (p,z)
    have he : Measurable e := measurable_id.prodMk measurable_const
    let F (p : (ScreeningRegionalInput n × ScreeningRegionalInput n) × UnitTorus) :=
      screeningEnergy m hm stage U p.1 p.2
    have hF : Measurable F := measurable_screeningEnergy m hm stage U
    change Measurable (F ∘ e)
    exact hF.comp he
  have hOriginal : μ.map (fun p ↦ (inside p,outside p)) = ν.prod (μ.map outside) :=
    (indepFun_iff_map_prod_eq_prod_map_map hIn.aemeasurable hOut.aemeasurable).mp
      (indepFun_screeningRegionalInput_compl φ W hε E A hA L q C hC)
  have hResample := measurePreserving_replaceInside μ ν outside hOut
  change (μ.prod ν).map (R ∘ fun p ↦ (p.2,outside p.1)) = _
  rw [← Measure.map_map hR hResample.measurable,hResample.map_eq,← hOriginal,
    Measure.map_map hR (hIn.prodMk hOut)]
  apply Measure.map_congr
  filter_upwards [physicalScreening_eq_reconstruction φ W m hm hB hε strength counterterm L q E A hA C hC]
    with p hp
  exact (screeningEnergy_eq_of_agree m hm stage V U p (inside p,outside p) z (fun x _ ↦ hp x)).symm

end FixedMass
