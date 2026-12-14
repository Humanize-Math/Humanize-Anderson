import FixedMass.RegionalNoiseProbeReconstruction
import FixedMass.RegionalCandidateResampling
import FixedMass.ScreeningRegionByScale

/-! Product representation of the actual finite path by its independent
inside and outside regional data. The arrays include dense probes on
the whole torus and on the ball where the two paths must agree. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ContinuousMap FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

abbrev ScreeningRegionalInput (n : ℕ) := (ℕ ⊕ ℕ → ℝ) × (Fin n → UnitTorusCandidate)

def screeningProbeLocation (E : Set UnitTorus) [Nonempty E] : ℕ ⊕ ℕ → UnitTorus :=
  Sum.elim (TopologicalSpace.denseSeq UnitTorus) (fun i ↦ (TopologicalSpace.denseSeq E i).1)

def screeningRegionalProbe (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A) (i : ℕ ⊕ ℕ) :
    RealTorusL2 :=
  whiteNoiseRegionalTest A hA (φ.test hε (screeningProbeLocation E i))

theorem screeningRegionalProbe_zero_outside (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A) (i : ℕ ⊕ ℕ) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ A → screeningRegionalProbe φ hε E A hA i y = 0 := by
  filter_upwards [whiteNoiseRegionalTest_coe A hA (φ.test hε (screeningProbeLocation E i))]
    with y hy hOut
  exact hy.trans (indicator_of_not_mem hOut _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

def screeningRegionalInput (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (E : Set UnitTorus) [Nonempty E]
    (A : Set UnitTorus) (hA : MeasurableSet A) (C : Fin n → Set UnitTorus)
    (p : Ω × (Fin n → UnitTorusCandidate)) : ScreeningRegionalInput n :=
  (fun i ↦ W.evaluate (screeningRegionalProbe φ hε E A hA i) p.1,
    fun i ↦ restrictCandidates (C i ×ˢ univ) (p.2 i))

omit [IsProbabilityMeasure P] in
theorem measurable_screeningRegionalInput (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (E : Set UnitTorus) [Nonempty E]
    (A : Set UnitTorus) (hA : MeasurableSet A) (C : Fin n → Set UnitTorus)
    (hC : ∀ i, MeasurableSet (C i)) :
    Measurable (screeningRegionalInput φ W hε E A hA C) :=
  (measurable_pi_lambda _ fun i ↦ (W.measurable_evaluate
    (screeningRegionalProbe φ hε E A hA i)).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun i ↦
      (measurable_restrictCandidates ((hC i).prod MeasurableSet.univ)).comp
        ((measurable_pi_apply i).comp measurable_snd))

theorem indepFun_screeningRegionalInput_compl (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (E : Set UnitTorus) [Nonempty E]
    (A : Set UnitTorus) (hA : MeasurableSet A)
    (L : ℝ) (q : Fin n → ScreeningRadius) (C : Fin n → Set UnitTorus)
    (hC : ∀ i, MeasurableSet (C i)) :
    IndepFun (screeningRegionalInput φ W hε E A hA C)
      (screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ))
      (physicalScreeningProductLaw P L q) :=
  whiteNoise_markedCandidateSchedule_disjoint_regions W disjoint_compl_right
    (screeningRegionalProbe φ hε E A hA) (screeningRegionalProbe φ hε E Aᶜ hA.compl)
    (screeningRegionalProbe_zero_outside φ hε E A hA)
    (screeningRegionalProbe_zero_outside φ hε E Aᶜ hA.compl)
    L q C (fun i ↦ (C i)ᶜ) hC (fun i ↦ (hC i).compl) (fun _ ↦ disjoint_compl_right)

def screeningReconstructedNoise (p : ScreeningRegionalInput n × ScreeningRegionalInput n) :
    C(UnitTorus, ℂ) :=
  microscopicSampleFromProbes (fun i ↦ ((p.1.1 (.inl i) + p.2.1 (.inl i) : ℝ) : ℂ))

theorem measurable_screeningReconstructedNoise :
    Measurable (screeningReconstructedNoise (n := n)) := by
  apply measurable_microscopicSampleFromProbes.comp
  apply measurable_pi_lambda
  intro i
  exact Complex.continuous_ofReal.measurable.comp
    (((measurable_pi_apply (Sum.inl i)).comp measurable_fst.fst).add
      ((measurable_pi_apply (Sum.inl i)).comp measurable_snd.fst))

def screeningReconstructedSample (C : Fin n → Set UnitTorus)
    (p : ScreeningRegionalInput n × ScreeningRegionalInput n) :
    C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate) :=
  (screeningReconstructedNoise p, fun i ↦ appendCandidates
    (restrictCandidates (C i ×ˢ univ) (p.1.2 i),
      restrictCandidates ((C i)ᶜ ×ˢ univ) (p.2.2 i)))

theorem measurable_screeningReconstructedSample (C : Fin n → Set UnitTorus)
    (hC : ∀ i, MeasurableSet (C i)) : Measurable (screeningReconstructedSample C) := by
  apply measurable_screeningReconstructedNoise.prodMk
  apply measurable_pi_lambda
  intro i
  exact (measurable_appendCandidates (0,0)).comp
    (((measurable_restrictCandidates ((hC i).prod MeasurableSet.univ)).comp
      ((measurable_pi_apply i).comp measurable_fst.snd)).prodMk
      ((measurable_restrictCandidates ((hC i).compl.prod MeasurableSet.univ)).comp
        ((measurable_pi_apply i).comp measurable_snd.snd)))

def physicalRegionalScreeningReconstruction (m : ℝ) (hm : 0 < m)
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ) (q : Fin n → ScreeningRadius)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) :
    ScreeningPotentialSection (ScreeningRegionalInput n × ScreeningRegionalInput n) :=
  (physicalScreeningOnProduct m hm (canonicalClampedScreeningInitial hB strength ε counterterm) q).reindex
    (screeningReconstructedSample C) (measurable_screeningReconstructedSample C hC)

private theorem complement_markedRegion (C : Set UnitTorus) :
    (C ×ˢ (univ : Set ℝ))ᶜ = Cᶜ ×ˢ univ := by
  ext p
  simp

omit [IsProbabilityMeasure P] in
/-- Grouping the data into independent regions and then reconstructing
recovers the actual screened potential at every point. -/
theorem physicalScreening_eq_reconstruction (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) :
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    let V := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
    ∀ᵐ p ∂physicalScreeningProductLaw P L q, ∀ x,
      U.value (p,x) = V.value ((screeningRegionalInput φ W hε E A hA C p,
        screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ) p),x) := by
  intro U V
  let F := screeningRegionalInput φ W hε E A hA C
  let G := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hNoise : ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      φ.sample W ε p.1 = screeningReconstructedNoise (F p,G p) :=
    Measure.quasiMeasurePreserving_fst.ae (φ.sample_eq_of_regionalGaussianInputs W hε A hA)
  filter_upwards [hNoise] with p hp
  intro x
  let p' := screeningReconstructedSample C (F p,G p)
  have hEntries (i : Fin n) : (p.2 i).sameEntries (p'.2 i) := by
    change (p.2 i).sameEntries (appendCandidates
      (restrictCandidates (C i ×ˢ univ) (restrictCandidates (C i ×ˢ univ) (p.2 i)),
        restrictCandidates ((C i)ᶜ ×ˢ univ) (restrictCandidates ((C i)ᶜ ×ˢ univ) (p.2 i))))
    rw [restrictCandidates_of_subset (subset_refl _), restrictCandidates_of_subset (subset_refl _),
      ← complement_markedRegion]
    exact fun f ↦ (exists_groupedCandidates_iff (C i ×ˢ univ) (p.2 i) f).symm
  have hInitial (y : UnitTorus) :
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)).value (p.1,y) =
        (canonicalClampedScreeningInitial hB strength ε counterterm).value (p'.1,y) := by
    have h : φ.sample W ε p.1 y = p'.1 y := congrArg (fun u : C(UnitTorus, ℂ) ↦ u y) hp
    change max (-B / ε ^ 2) (min (B / ε ^ 2) (coupling strength ε * (φ.sample W ε p.1 y).re)) -
      counterterm = max (-B / ε ^ 2) (min (B / ε ^ 2) (coupling strength ε * (p'.1 y).re)) -
        counterterm
    rw [h]
  exact physicalScreeningOnProduct_eq_on_ball_of_sameEntries m hm _ _ q p p' x 0
    (fun i ↦ (hEntries i).restrict _) (fun y _ ↦ hInitial y) x (Metric.mem_closedBall_self le_rfl)

/-- On the product of the actual regional marginal laws, changing the
exterior inputs leaves the output on its retained ball unchanged almost surely. -/
theorem physicalRegionalScreeningReconstruction_eq_on_ball (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (z : UnitTorus) {R M : ℝ} (hReach : R + screeningScheduleInputReach q ≤ M)
    [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A)
    (hGauss : Metric.closedBall z (M + ε * φ.radius) ⊆ A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (hCandidates : ∀ i, Metric.closedBall z (R + screeningScheduleCentreReach q i) ⊆ C i) :
    let μ := physicalScreeningProductLaw P L q
    let E := Metric.closedBall z M
    let μ₀ := μ.map (screeningRegionalInput φ W hε E A hA C)
    let μ₁ := μ.map (screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ))
    let U := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
    ∀ᵐ a ∂μ₀, ∀ᵐ b ∂μ₁, ∀ᵐ b' ∂μ₁, ∀ x ∈ Metric.closedBall z R,
      U.value ((a,b'),x) = U.value ((a,b),x) := by
  intro μ E μ₀ μ₁ U
  let F := screeningRegionalInput φ W hε E A hA C
  let G := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hF : Measurable F := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hG : Measurable G :=
    measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  have hJoint : μ.map (fun p ↦ (F p,G p)) = μ₀.prod μ₁ :=
    (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mp
      (indepFun_screeningRegionalInput_compl φ W hε E A hA L q C hC)
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map hF.aemeasurable
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map hG.aemeasurable
  let d := TopologicalSpace.denseSeq E
  let Agree (p : ScreeningRegionalInput n × ScreeningRegionalInput n) :=
    ∀ i : ℕ, screeningReconstructedNoise p (d i).1 = (p.1.1 (.inr i) : ℂ)
  have hAgreeSet : MeasurableSet {p | Agree p} := by
    dsimp only [Agree]
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      ((ContinuousMap.evalCLM ℂ (d i).1).continuous.measurable.comp measurable_screeningReconstructedNoise)
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply (Sum.inr i : ℕ ⊕ ℕ)).comp measurable_fst.fst))
  have hNoise : ∀ᵐ p ∂μ, φ.sample W ε p.1 = screeningReconstructedNoise (F p,G p) :=
    Measure.quasiMeasurePreserving_fst.ae (φ.sample_eq_of_regionalGaussianInputs W hε A hA)
  have hEval (i : ℕ) : ∀ᵐ p ∂μ, φ.sample W ε p.1 (d i).1 = ((F p).1 (.inr i) : ℂ) := by
    have hSupp : ∀ᵐ y ∂(volume : Measure UnitTorus),
        y ∉ A → φ.test hε (d i).1 y = 0 :=
      (φ.test_zero_outside_enlargedBall hε z M (d i).2).mono fun _ hn hOut ↦
        hn (fun hIn ↦ hOut (hGauss hIn))
    have hPart : screeningRegionalProbe φ hε E A hA (.inr i) = φ.test hε (d i).1 :=
      whiteNoiseRegionalTest_eq_self_of_support A hA _ hSupp
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (φ.sample_ae W hε (d i).1)] with p hp
    change φ.sample W ε p.1 (d i).1 =
      (W.evaluate (screeningRegionalProbe φ hε E A hA (.inr i)) p.1 : ℂ)
    rw [hPart]
    exact hp
  have hAlmost : ∀ᵐ p ∂μ₀.prod μ₁, Agree p := by
    rw [← hJoint, ae_map_iff (hF.prodMk hG).aemeasurable hAgreeSet]
    filter_upwards [hNoise,ae_all_iff.2 hEval] with p hp hP
    intro i
    rw [← hp]
    exact hP i
  filter_upwards [Measure.ae_ae_of_ae_prod hAlmost] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [ha] with b' hb'
  have hAgree : (fun x : E ↦ screeningReconstructedNoise (a,b') x.1) =
      fun x : E ↦ screeningReconstructedNoise (a,b) x.1 :=
    (TopologicalSpace.denseRange_denseSeq E).equalizer
      ((screeningReconstructedNoise (a,b')).continuous.comp continuous_subtype_val)
      ((screeningReconstructedNoise (a,b)).continuous.comp continuous_subtype_val)
      (funext fun i ↦ (hb' i).trans (hb i).symm)
  apply physicalScreeningOnProduct_eq_on_ball_of_sameEntries m hm
    (canonicalClampedScreeningInitial hB strength ε counterterm)
    (canonicalClampedScreeningInitial hB strength ε counterterm) q
    (screeningReconstructedSample C (a,b')) (screeningReconstructedSample C (a,b)) z R
  · intro i f
    let D := screeningCentreRegion z (R + screeningScheduleCentreReach q i)
    have hD : D ⊆ C i ×ˢ (univ : Set ℝ) := fun p hp ↦ ⟨hCandidates i hp,mem_univ _⟩
    have h₁ := sameEntries_restrict_groupedCandidates_of_subset hD (a.2 i) (b'.2 i) f
    have h₂ := sameEntries_restrict_groupedCandidates_of_subset hD (a.2 i) (b.2 i) f
    change (∃ j, f ((restrictCandidates D (appendCandidates
      (restrictCandidates (C i ×ˢ univ) (a.2 i),restrictCandidates ((C i)ᶜ ×ˢ univ) (b'.2 i)))).2 j)) ↔
      ∃ j, f ((restrictCandidates D (appendCandidates
        (restrictCandidates (C i ×ˢ univ) (a.2 i),restrictCandidates ((C i)ᶜ ×ˢ univ) (b.2 i)))).2 j)
    rw [← complement_markedRegion]
    exact h₁.trans h₂.symm
  · intro x hx
    have hx' : x ∈ E := Metric.closedBall_subset_closedBall hReach hx
    have h := congrFun hAgree ⟨x,hx'⟩
    change max (-B / ε ^ 2) (min (B / ε ^ 2)
        (coupling strength ε * (screeningReconstructedNoise (a,b') x).re)) - counterterm =
      max (-B / ε ^ 2) (min (B / ε ^ 2)
        (coupling strength ε * (screeningReconstructedNoise (a,b) x).re)) - counterterm
    rw [h]

end FixedMass
