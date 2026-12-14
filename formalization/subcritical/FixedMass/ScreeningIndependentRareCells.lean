import FixedMass.ScreeningIndependentCells
import FixedMass.ScreeningLastJump
import FixedMass.ScreeningEnergyLaw

/-! Independent support-cell envelopes for the actual last screening jump. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

variable {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}

/-- Cell envelope viewed on the original joint experiment. -/
def physicalScreeningLastJumpCellException (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin (n + 1) → ScreeningRadius)
    (z : UnitTorus) (R : ℝ) : Set (Ω × (Fin (n + 1) → UnitTorusCandidate)) :=
  screeningLastView ⁻¹' screeningCellException m hm (q (Fin.last n))
    (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)) z R

theorem measurableSet_physicalScreeningLastJumpCellException (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin (n + 1) → ScreeningRadius)
    (z : UnitTorus) (R : ℝ) :
    MeasurableSet (physicalScreeningLastJumpCellException m hm U q z R) :=
  (measurableSet_screeningCellException m hm _ _ z R).preimage measurable_screeningLastView

/-- Every actual cell envelope has the same quantitative upper bound,
using the local Rayleigh lower tail evaluated only at the origin. -/
theorem measure_physicalScreeningLastJumpCellException_le_of_origin (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {D B ε : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) (q : Fin (n + 1) → ScreeningRadius)
    (hWidth : (q (Fin.last n)).width = B * (q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8) (z : UnitTorus) (a : ℝ≥0∞)
    (hRare :
      let Q := q (Fin.last n)
      let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)
      physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {p | screeningEnergy m hm Q (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
          p 0 < 5 * Q.delta} ≤ a) :
    let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε)
      (φ.measurable_sample W ε)
    physicalScreeningProductLaw P L q
      (physicalScreeningLastJumpCellException m hm U q z (q (Fin.last n)).radius) ≤
      ENNReal.ofReal ((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * a +
      ENNReal.ofReal (Real.exp (-((B / 8) ^ 4 * L ^ 2))) := by
  intro U
  let Q := q (Fin.last n)
  let q₀ := q ∘ Fin.castSucc
  let V := physicalScreeningOnProduct m hm U q₀
  let E := screeningCellException m hm Q V z Q.radius
  have hLaw := measurePreserving_screeningLastView P L q
  have hE := measurableSet_screeningCellException m hm Q V z Q.radius
  change physicalScreeningProductLaw P L q (screeningLastView ⁻¹' E) ≤ _
  rw [← Measure.map_apply hLaw.measurable hE, hLaw.map_eq]
  apply measure_screeningCellException_radius_le _ m hm Q V L B z a hB hWidth hSmall
  intro x _
  exact (measure_physicalScreeningEnergy_lt_eq φ W m hm hD hε strength counterterm L
    q₀ Q x 0 (5 * Q.delta)).le.trans hRare

/-- The measurable indicators dominating the support of the last jump
are mutually independent within each collection of separated cells. -/
theorem iIndepFun_physicalScreeningLastJumpCellException (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) (q : Fin (n + 1) → ScreeningRadius)
    (z : J → UnitTorus) (R M : J → ℝ) (hR : ∀ j, 0 ≤ R j)
    (hReach : ∀ j, R j + (q (Fin.last n)).inputReach +
      screeningScheduleInputReach (q ∘ Fin.castSucc) ≤ M j)
    (hDis : Pairwise fun i j ↦ Disjoint
      (Metric.closedBall (z i) (M i + ε * φ.radius))
      (Metric.closedBall (z j) (M j + ε * φ.radius)))
    (C : J → Fin (n + 1) → Set UnitTorus) (hC : ∀ j k, MeasurableSet (C j k))
    (hCPrefix : ∀ j k, Metric.closedBall (z j) (R j + (q (Fin.last n)).inputReach +
      screeningScheduleCentreReach (q ∘ Fin.castSucc) k) ⊆ C j k.castSucc)
    (hCLast : ∀ j, Metric.closedBall (z j) (R j + (q (Fin.last n)).centreReach) ⊆ C j (Fin.last n))
    (hCover : ∀ j, Metric.closedBall (z j) ((q (Fin.last n)).width / 16) ⊆ C j (Fin.last n))
    (hDisC : Pairwise fun i j ↦ ∀ k, Disjoint (C i k) (C j k)) :
    let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
      (φ.measurable_sample W ε)
    iIndepFun (fun j ↦ (physicalScreeningLastJumpCellException m hm U q (z j) (R j)).indicator
      (fun _ ↦ (1 : ℝ))) (physicalScreeningProductLaw P L q) := by
  let Q := q (Fin.last n)
  let q₀ := q ∘ Fin.castSucc
  have hNonneg : 0 ≤ screeningScheduleInputReach q₀ :=
    Finset.sum_nonneg fun i _ ↦ (q₀ i).inputReach_nonneg
  have hM (j : J) : 0 ≤ M j :=
    (add_nonneg (add_nonneg (hR j) Q.inputReach_nonneg) hNonneg).trans (hReach j)
  let E (j : J) := Metric.closedBall (z j) (M j)
  letI : ∀ j, Nonempty (E j) := fun j ↦ ⟨⟨z j,Metric.mem_closedBall_self (hM j)⟩⟩
  letI : ∀ j, CompactSpace (E j) := fun _ ↦
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
    (φ.measurable_sample W ε)
  let V (j : J) := regionalClampedScreeningInitial hB strength ε counterterm (E j)
    Metric.isClosed_closedBall.measurableSet
  let F (j : J) : (RegionalNoiseSample (E j) × (Fin (n + 1) → UnitTorusCandidate)) → ℝ :=
    (physicalScreeningLastJumpCellException m hm (V j) q (z j) (R j)).indicator (fun _ ↦ 1)
  have hF (j : J) : Measurable (F j) := measurable_const.indicator
    (measurableSet_physicalScreeningLastJumpCellException m hm (V j) q (z j) (R j))
  have h := iIndepFun_regionalScreeningInputs φ W hε z M hM hDis L q C hC hDisC
  apply (h.comp F hF).congr
  intro j
  refine Filter.Eventually.of_forall fun p ↦ ?_
  let p' : RegionalNoiseSample (E j) × (Fin (n + 1) → UnitTorusCandidate) :=
    (φ.regionalSample W ε (E j) p.1, fun k ↦ restrictCandidates (C j k ×ˢ univ) (p.2 k))
  have hPrefix (x) (hx : x ∈ Metric.closedBall (z j) (R j + Q.inputReach)) :
      (physicalScreeningOnProduct m hm U q₀).value ((screeningLastView p).1,x) =
        (physicalScreeningOnProduct m hm (V j) q₀).value ((screeningLastView p').1,x) :=
    physicalScreeningOnProduct_eq_regionalByScale m hm U (V j) q₀ (screeningLastView p).1
      p'.1 (z j) (R j + Q.inputReach) (fun k ↦ C j k.castSucc) (hCPrefix j)
      (fun y hy ↦ (regionalClampedScreeningInitial_eq_of_mem φ W hB strength ε counterterm
        (E j) Metric.isClosed_closedBall.measurableSet p.1
        (Metric.closedBall_subset_closedBall (hReach j) hy)).symm) x hx
  have hEvent : p ∈ physicalScreeningLastJumpCellException m hm U q (z j) (R j) ↔
      p' ∈ physicalScreeningLastJumpCellException m hm (V j) q (z j) (R j) :=
    screeningCellException_iff_of_agree m hm Q (physicalScreeningOnProduct m hm U q₀)
      (physicalScreeningOnProduct m hm (V j) q₀) (screeningLastView p).1 (screeningLastView p').1
      (p.2 (Fin.last n)) (z j) (R j) (C j (Fin.last n)) (hCLast j) (hCover j) hPrefix
  change F j p' =
    (physicalScreeningLastJumpCellException m hm U q (z j) (R j)).indicator (fun _ ↦ 1) p
  dsimp only [F]
  by_cases hp : p ∈ physicalScreeningLastJumpCellException m hm U q (z j) (R j)
  · rw [indicator_of_mem (hEvent.mp hp), indicator_of_mem hp]
  · rw [indicator_of_not_mem (fun hh ↦ hp (hEvent.mpr hh)), indicator_of_not_mem hp]

end FixedMass
