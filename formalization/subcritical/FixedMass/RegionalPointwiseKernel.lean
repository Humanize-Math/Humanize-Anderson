import FixedMass.ScreeningIndependentClusters
import FixedMass.ScreeningLowerExtension
import FixedMass.PhysicalHeatKernelUniformComparison
import FixedMass.PhysicalHeatKernelSpatialDecay
import FixedMass.ScreeningPathLaw

/-! Independent local approximations to actual pointwise kernel slots.
The lower extension is used only to preserve the spectral gap outside
the region that determines the approximation. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance (z : UnitTorus) (M : ℝ) : CompactSpace (Metric.closedBall z M) :=
  isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact

set_option maxHeartbeats 1300000

abbrev RegionalPointwiseInput (n : ℕ) (z : UnitTorus) (M : ℝ) :=
  RegionalNoiseSample (Metric.closedBall z M) × (Fin n → UnitTorusCandidate)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

def regionalPointwiseInput (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε : ℝ) (q : Fin n → ScreeningRadius) (z : UnitTorus) (R M : ℝ)
    (p : Ω × (Fin n → UnitTorusCandidate)) : RegionalPointwiseInput n z M :=
  (φ.regionalSample W ε (Metric.closedBall z M) p.1,
    fun k ↦ restrictCandidates (Metric.closedBall z (R + screeningScheduleCentreReach q k) ×ˢ univ) (p.2 k))

theorem measurable_regionalPointwiseInput (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε : ℝ) (q : Fin n → ScreeningRadius) (z : UnitTorus) (R M : ℝ) (hM : 0 ≤ M) :
    Measurable (regionalPointwiseInput φ W ε q z R M) := by
  letI : Nonempty (Metric.closedBall z M) := ⟨⟨z,Metric.mem_closedBall_self hM⟩⟩
  exact ((φ.measurable_regionalSample W ε (Metric.closedBall z M)).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun k ↦ (measurable_restrictCandidates
      (Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ)).comp
        ((measurable_pi_apply k).comp measurable_snd))

def regionalPointwiseScreening (m : ℝ) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (q : Fin n → ScreeningRadius) (z : UnitTorus)
    (R M outsideBound : ℝ) : ScreeningPotentialSection (RegionalPointwiseInput n z M) :=
  (physicalScreeningOnProduct m hm (regionalClampedScreeningInitial hB strength ε counterterm
    (Metric.closedBall z M) Metric.isClosed_closedBall.measurableSet) q).lowerOutside
      (Metric.closedBall z R) Metric.isClosed_closedBall.measurableSet outsideBound

theorem regionalPointwiseScreening_eq_on_ball (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (m : ℝ) (hm : 0 < m)
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (q : Fin n → ScreeningRadius) (z : UnitTorus) {R M : ℝ}
    (hM : 0 ≤ M) (hReach : R + screeningScheduleInputReach q ≤ M) (outsideBound : ℝ)
    (p : Ω × (Fin n → UnitTorusCandidate)) :
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    let V := regionalPointwiseScreening m hm hB strength ε counterterm q z R M outsideBound
    ∀ x ∈ Metric.closedBall z R,
      V.value (regionalPointwiseInput φ W ε q z R M p,x) = U.value (p,x) := by
  intro U V x hx
  let E := Metric.closedBall z M
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  letI : Nonempty E := ⟨⟨z,Metric.mem_closedBall_self hM⟩⟩
  let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
  let V₀ := regionalClampedScreeningInitial hB strength ε counterterm E hE
  let p' := regionalPointwiseInput φ W ε q z R M p
  have hOn : V.value (p',x) = (physicalScreeningOnProduct m hm V₀ q).value (p',x) :=
    (physicalScreeningOnProduct m hm V₀ q).lowerOutside_eq_on Metric.isClosed_closedBall.measurableSet
      outsideBound p' x hx
  refine hOn.trans ?_
  exact (physicalScreeningOnProduct_eq_regionalByScale m hm U₀ V₀ q p (φ.regionalSample W ε E p.1)
    z R (fun k ↦ Metric.closedBall z (R + screeningScheduleCentreReach q k))
    (fun _ ↦ Subset.rfl) (fun u hu ↦ (regionalClampedScreeningInitial_eq_of_mem
      φ W hB strength ε counterterm E hE p.1 (Metric.closedBall_subset_closedBall hReach hu)).symm) x hx).symm

theorem regionalPointwiseScreening_gap (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r δ B : ℝ} (hm : 0 < m) (hr : 0 < r) (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (q : Fin n → ScreeningRadius) (z : UnitTorus) {R M : ℝ}
    (hM : 0 ≤ M) (hReach : R + screeningScheduleInputReach q ≤ M)
    (p : Ω × (Fin n → UnitTorusCandidate)) :
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    let V := regionalPointwiseScreening m hm hB strength ε counterterm q z R M U.bound
    physicalScreeningGapAt m hm hr δ (U.operator p) →
      physicalScreeningGapAt m hm hr δ (V.operator (regionalPointwiseInput φ W ε q z R M p)) := by
  intro U V hGap
  let p' := regionalPointwiseInput φ W ε q z R M p
  let E := Metric.closedBall z M
  let V₀ := regionalClampedScreeningInitial hB strength ε counterterm E Metric.isClosed_closedBall.measurableSet
  let Vraw := physicalScreeningOnProduct m hm V₀ q
  have hOn (x : UnitTorus) (hx : x ∈ Metric.closedBall z R) : Vraw.value (p',x) = U.value (p,x) := by
    have h := regionalPointwiseScreening_eq_on_ball φ W m hm hB strength ε counterterm q z
      hM hReach U.bound p x hx
    change (Vraw.lowerOutside (Metric.closedBall z R) Metric.isClosed_closedBall.measurableSet
      U.bound).value (p',x) = U.value (p,x) at h
    rwa [Vraw.lowerOutside_eq_on Metric.isClosed_closedBall.measurableSet _ p' x hx] at h
  exact physicalScreeningGapAt_of_section_value_le hm hr U V p p' hGap
    (U.lowerOutside_le_of_eq_on Vraw p p' Metric.isClosed_closedBall.measurableSet hOn)

variable [IsProbabilityMeasure P]

theorem indepFun_regionalPointwiseInput_groups {I J : Type*} [Countable I] [Countable J]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (L : ℝ) (q : Fin n → ScreeningRadius)
    (x : I → UnitTorus) (y : J → UnitTorus) (R M : I → ℝ) (S N : J → ℝ)
    (hM : ∀ i, 0 ≤ M i) (hN : ∀ j, 0 ≤ N j)
    (hRM : ∀ i, R i + screeningScheduleInputReach q ≤ M i)
    (hSN : ∀ j, S j + screeningScheduleInputReach q ≤ N j)
    (hDis : ∀ i j, Disjoint (Metric.closedBall (x i) (M i + ε * φ.radius))
      (Metric.closedBall (y j) (N j + ε * φ.radius))) :
    IndepFun (fun p i ↦ regionalPointwiseInput φ W ε q (x i) (R i) (M i) p)
      (fun p j ↦ regionalPointwiseInput φ W ε q (y j) (S j) (N j) p)
      (physicalScreeningProductLaw P L q) := by
  let C (i : I) (k : Fin n) := Metric.closedBall (x i) (R i + screeningScheduleCentreReach q k)
  let D (j : J) (k : Fin n) := Metric.closedBall (y j) (S j + screeningScheduleCentreReach q k)
  have hDiff : 0 ≤ ε * φ.radius := mul_nonneg hε.le φ.radius_nonneg
  have hCD (i : I) (j : J) (k : Fin n) : Disjoint (C i k) (D j k) :=
    (hDis i j).mono (Metric.closedBall_subset_closedBall
      (((add_le_add_left (screeningScheduleCentreReach_le_inputReach q k) _).trans (hRM i)).trans
        (le_add_of_nonneg_right hDiff)))
      (Metric.closedBall_subset_closedBall
        (((add_le_add_left (screeningScheduleCentreReach_le_inputReach q k) _).trans (hSN j)).trans
          (le_add_of_nonneg_right hDiff)))
  have hInd := indepFun_regionalScreeningInputs_grouped_with_probes φ W hε x y M N hM hN hDis
    (fun (_ : I) (_ : Unit) ↦ 0) (fun (_ : J) (_ : Unit) ↦ 0)
    (fun _ _ ↦ (Lp.coeFn_zero ℝ 2 _).mono (fun _ h _ ↦ h))
    (fun _ _ ↦ (Lp.coeFn_zero ℝ 2 _).mono (fun _ h _ ↦ h))
    L q C D (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)
    (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet) hCD
  let F (u : ∀ i, (RegionalNoiseSample (Metric.closedBall (x i) (M i)) × (Unit → ℝ)) ×
      (Fin n → UnitTorusCandidate)) (i : I) := ((u i).1.1,(u i).2)
  let G (u : ∀ j, (RegionalNoiseSample (Metric.closedBall (y j) (N j)) × (Unit → ℝ)) ×
      (Fin n → UnitTorusCandidate)) (j : J) := ((u j).1.1,(u j).2)
  have hF : Measurable F := measurable_pi_lambda _ fun i ↦
    (measurable_fst.fst.prodMk measurable_snd).comp (measurable_pi_apply i)
  have hG : Measurable G := measurable_pi_lambda _ fun j ↦
    (measurable_fst.fst.prodMk measurable_snd).comp (measurable_pi_apply j)
  exact hInd.comp hF hG

end FixedMass
