import FixedMass.ScreeningLocality
import FixedMass.MicroscopicNoiseLocality

/-! Independent local views of the actual finite screening path.
The deterministic enlargement for screening and the microscopic
mollifier enlargement are kept explicit. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ContinuousMap FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def regionalClampedValue (B strength ε counterterm : ℝ)
    {E : Set UnitTorus} (p : RegionalNoiseSample E × UnitTorus) : ℝ := by
  classical
  exact if hx : p.2 ∈ E then
    max (-B / ε ^ 2) (min (B / ε ^ 2) (coupling strength ε * p.1 ⟨p.2,hx⟩)) - counterterm
    else 0

private theorem measurable_regionalClampedValue (B strength ε counterterm : ℝ)
    {E : Set UnitTorus} (hE : MeasurableSet E) [CompactSpace E] :
    Measurable (regionalClampedValue B strength ε counterterm (E := E)) := by
  let D : Set (RegionalNoiseSample E × UnitTorus) := Prod.snd ⁻¹' E
  let τ (p : D) : RegionalNoiseSample E × E := (p.1.1, ⟨p.1.2,p.2⟩)
  have hD : MeasurableSet D := hE.preimage measurable_snd
  have hτ₂ : Measurable (fun p : D => (⟨p.1.2,p.2⟩ : E)) :=
    (show Measurable (fun p : D => p.1.2) from
      measurable_snd.comp measurable_subtype_coe).subtype_mk
  have hτ : Measurable τ := (measurable_fst.comp measurable_subtype_coe).prodMk hτ₂
  have hEvalSwap : Measurable (fun p : E × RegionalNoiseSample E ↦ p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun u => u.continuous)
      (fun x ↦ (ContinuousMap.evalCLM ℝ x).continuous.measurable)
  have hEval : Measurable (fun p : RegionalNoiseSample E × E ↦ p.1 p.2) :=
    hEvalSwap.comp measurable_swap
  let F (p : D) := max (-B / ε ^ 2) (min (B / ε ^ 2) (coupling strength ε * (τ p).1 (τ p).2)) - counterterm
  have hF : Measurable F := (measurable_const.max (measurable_const.min
    (measurable_const.mul (hEval.comp hτ)))).sub_const _
  have hExt := (MeasurableEmbedding.subtype_coe hD).measurable_extend hF
    (measurable_const (a := (0 : ℝ)))
  convert hExt using 1
  funext p
  by_cases hx : p.2 ∈ E
  · have h₁ := (Subtype.coe_injective : Injective (Subtype.val : D → _)).extend_apply
      F (fun _ ↦ 0) ⟨p,hx⟩
    rw [h₁]
    simp only [regionalClampedValue, dif_pos hx, F, τ]
  · rw [extend_apply' _ _ _ (by rintro ⟨q,rfl⟩; exact hx q.2)]
    simp only [regionalClampedValue, dif_neg hx]

/-- Local initial potential built only from the actual real sample
on the indicated region and extended by zero. -/
def regionalClampedScreeningInitial {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (E : Set UnitTorus) (hE : MeasurableSet E) [CompactSpace E] :
    ScreeningPotentialSection (RegionalNoiseSample E) where
  value := regionalClampedValue B strength ε counterterm
  measurable_value := measurable_regionalClampedValue B strength ε counterterm hE
  bound := B / ε ^ 2 + |counterterm|
  bound_nonneg := add_nonneg (div_nonneg hB (sq_nonneg _)) (abs_nonneg _)
  abs_le_bound p := by
    have hM : 0 ≤ B / ε ^ 2 := div_nonneg hB (sq_nonneg _)
    unfold regionalClampedValue
    split_ifs with hp
    · apply (abs_sub _ _).trans
      apply add_le_add_right
      apply abs_le.mpr
      have hNeg : -B / ε ^ 2 = -(B / ε ^ 2) := neg_div (ε ^ 2) B
      rw [hNeg]
      exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr hM |>.trans hM) (min_le_left _ _)⟩
    · rw [abs_zero]
      exact add_nonneg hM (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem regionalClampedScreeningInitial_reindex
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (E : Set UnitTorus) (hE : MeasurableSet E) [CompactSpace E] [Nonempty E] :
    (regionalClampedScreeningInitial hB strength ε counterterm E hE).reindex
      (φ.regionalSample W ε E) (φ.measurable_regionalSample W ε E) =
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
          (φ.measurable_sample W ε)).zeroOutside E hE := by
  apply ScreeningPotentialSection.ext_value_bound
  · funext p
    change regionalClampedValue B strength ε counterterm (φ.regionalSample W ε E p.1,p.2) =
      (Prod.snd ⁻¹' E).indicator
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
          (φ.measurable_sample W ε)).value p
    by_cases hp : p.2 ∈ E
    · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' E from hp)]
      simp only [regionalClampedValue, dif_pos hp]
      rfl
    · rw [indicator_of_not_mem (show p ∉ Prod.snd ⁻¹' E from hp)]
      simp only [regionalClampedValue, dif_neg hp]
  · rfl

theorem regionalClampedScreeningInitial_eq_of_mem
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (E : Set UnitTorus) (hE : MeasurableSet E) [CompactSpace E] [Nonempty E]
    (ω : Ω) {x : UnitTorus} (hx : x ∈ E) :
    (regionalClampedScreeningInitial hB strength ε counterterm E hE).value
        (φ.regionalSample W ε E ω,x) =
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)).value (ω,x) := by
  have h := congrArg (fun V : ScreeningPotentialSection Ω ↦ V.value (ω,x))
    (regionalClampedScreeningInitial_reindex φ W hB strength ε counterterm E hE)
  exact h.trans (indicator_of_mem (show (ω,x) ∈ Prod.snd ⁻¹' E from hx) _)

private def regionalScreeningInput {n : ℕ} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε : ℝ)
    (z : UnitTorus) (M : ℝ) (p : Ω × (Fin n → UnitTorusCandidate)) :
    RegionalNoiseSample (Metric.closedBall z M) × (Fin n → UnitTorusCandidate) :=
  (φ.regionalSample W ε (Metric.closedBall z M) p.1, (restrictScreeningSamples z M p).2)

private theorem physicalScreeningOnProduct_eq_regional {n : ℕ}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (q : Fin n → ScreeningRadius) (z : UnitTorus) (R M : ℝ)
    [Nonempty (Metric.closedBall z M)] [CompactSpace (Metric.closedBall z M)]
    (hReach : R + screeningScheduleInputReach q ≤ M) (p : Ω × (Fin n → UnitTorusCandidate))
    {x : UnitTorus} (hx : x ∈ Metric.closedBall z R) :
    (physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)) q).value (p,x) =
      (physicalScreeningOnProduct m hm
        (regionalClampedScreeningInitial hB strength ε counterterm (Metric.closedBall z M)
          Metric.isClosed_closedBall.measurableSet) q).value (regionalScreeningInput φ W ε z M p,x) := by
  rw [physicalScreeningOnProduct_localState m hm _ q p z R M hReach hx,
    ← regionalClampedScreeningInitial_reindex, ← physicalScreeningOnProduct_reindex]
  rfl

/-- Two local views of the actual screened potential are independent
when the balls enlarged backwards through the finite schedule,
and then by the microscopic mollifier radius, are disjoint. -/
theorem indepFun_physicalScreeningOnProduct_localViews [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (z₁ z₂ : UnitTorus) {R₁ R₂ M₁ M₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hReach₁ : R₁ + screeningScheduleInputReach q ≤ M₁)
    (hReach₂ : R₂ + screeningScheduleInputReach q ≤ M₂)
    (hDis : Disjoint (Metric.closedBall z₁ (M₁ + ε * φ.radius))
      (Metric.closedBall z₂ (M₂ + ε * φ.radius))) :
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)) q
    IndepFun (fun p (x : Metric.closedBall z₁ R₁) ↦ U.value (p,x.1))
      (fun p (x : Metric.closedBall z₂ R₂) ↦ U.value (p,x.1))
      (physicalScreeningProductLaw P L q) := by
  have hNonneg : 0 ≤ screeningScheduleInputReach q :=
    Finset.sum_nonneg fun i _ ↦ (q i).inputReach_nonneg
  have hM₁ : 0 ≤ M₁ := (add_nonneg hR₁ hNonneg).trans hReach₁
  have hM₂ : 0 ≤ M₂ := (add_nonneg hR₂ hNonneg).trans hReach₂
  let E₁ := Metric.closedBall z₁ M₁
  let E₂ := Metric.closedBall z₂ M₂
  letI : Nonempty E₁ := ⟨⟨z₁,Metric.mem_closedBall_self hM₁⟩⟩
  letI : Nonempty E₂ := ⟨⟨z₂,Metric.mem_closedBall_self hM₂⟩⟩
  letI : CompactSpace E₁ := isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  letI : CompactSpace E₂ := isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  have hSmall : Disjoint E₁ E₂ :=
    hDis.mono (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right
      (mul_nonneg hε.le φ.radius_nonneg))) (Metric.closedBall_subset_closedBall
        (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg)))
  let ν (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i : Fin n, IsProbabilityMeasure (ν i) :=
    fun i ↦ poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : IsProbabilityMeasure (Measure.pi ν) := Measure.pi.instIsProbabilityMeasure ν
  have hRegion (z : UnitTorus) (M : ℝ) :
      screeningCentreRegion z M = Metric.closedBall z M ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp [screeningCentreRegion]
  have hInd : IndepFun (regionalScreeningInput φ W ε z₁ M₁)
      (regionalScreeningInput φ W ε z₂ M₂) (physicalScreeningProductLaw P L q) :=
    indepFun_prodIndependentPairs (φ.measurable_regionalSample W ε E₁)
      (φ.measurable_regionalSample W ε E₂)
      (measurable_pi_lambda _ fun i =>
        (measurable_restrictCandidates (measurableSet_screeningCentreRegion z₁ M₁)).comp
          (measurable_pi_apply i))
      (measurable_pi_lambda _ fun i =>
        (measurable_restrictCandidates (measurableSet_screeningCentreRegion z₂ M₂)).comp
          (measurable_pi_apply i))
      (φ.indepFun_regionalSample W hε z₁ z₂ hM₁ hM₂ hDis)
      (by simp_rw [hRegion]
          exact indepFun_markedCandidateSchedule_disjoint L q (fun _ => E₁) (fun _ => E₂)
            (fun _ => Metric.isClosed_closedBall.measurableSet)
            (fun _ => Metric.isClosed_closedBall.measurableSet) (fun _ => hSmall))
  let V₁ := physicalScreeningOnProduct m hm
    (regionalClampedScreeningInitial hB strength ε counterterm E₁
      Metric.isClosed_closedBall.measurableSet) q
  let V₂ := physicalScreeningOnProduct m hm
    (regionalClampedScreeningInitial hB strength ε counterterm E₂
      Metric.isClosed_closedBall.measurableSet) q
  have hF₁ : Measurable (fun p (x : Metric.closedBall z₁ R₁) => V₁.value (p,x.1)) :=
    measurable_pi_lambda _ fun x => V₁.measurable_value.comp (measurable_id.prodMk measurable_const)
  have hF₂ : Measurable (fun p (x : Metric.closedBall z₂ R₂) => V₂.value (p,x.1)) :=
    measurable_pi_lambda _ fun x => V₂.measurable_value.comp (measurable_id.prodMk measurable_const)
  have h := hInd.comp hF₁ hF₂
  convert h using 1
  · funext p x
    exact physicalScreeningOnProduct_eq_regional φ W m hm hB strength ε counterterm q z₁
      R₁ M₁ hReach₁ p x.2
  · funext p x
    exact physicalScreeningOnProduct_eq_regional φ W m hm hB strength ε counterterm q z₂
      R₂ M₂ hReach₂ p x.2

end FixedMass
