import FixedMass.PhysicalJumpCellDecomposition
import FixedMass.RegionalScreeningObservable
import FixedMass.ScreeningPrefixLaw

/-! Reconstruction of the actual pre-jump section from the regional
inputs of the full marked schedule, on the same pair of samples. -/

open Filter Function MeasureTheory PAM4D Set
open ProbabilityTheory
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def screeningRegionalPrefix {n : ℕ} (p : ScreeningRegionalInput (n+1)) : ScreeningRegionalInput n :=
  (p.1,p.2 ∘ Fin.castSucc)

theorem measurable_screeningRegionalPrefix {n : ℕ} : Measurable (screeningRegionalPrefix (n := n)) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd)

private theorem measurePreserving_screeningLastPrefixView {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) {n : ℕ} (q : Fin (n+1) → ScreeningRadius) :
    MeasurePreserving (Prod.fst ∘ (screeningLastView (Ω := Ω))) (physicalScreeningProductLaw P L q)
      (physicalScreeningProductLaw P L (q ∘ Fin.castSucc)) := by
  have hCast : Fin.castLE (Nat.le_succ n) = Fin.castSucc := by
    funext i
    exact Fin.ext rfl
  simpa only [screeningPrefixView,hCast] using measurePreserving_screeningPrefixView P L (Nat.le_succ n) q

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

theorem measurePreserving_screeningRegionalPrefix
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (E : Set UnitTorus) [Nonempty E]
    (A : Set UnitTorus) (hA : MeasurableSet A) (L : ℝ)
    (q : Fin (n+1) → ScreeningRadius) (C : Fin (n+1) → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) :
    MeasurePreserving screeningRegionalPrefix
      ((physicalScreeningProductLaw P L q).map (screeningRegionalInput φ W hε E A hA C))
      ((physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).map
        (screeningRegionalInput φ W hε E A hA (C ∘ Fin.castSucc))) := by
  have h := measurePreserving_screeningLastPrefixView P L q
  have hF := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hG := measurable_screeningRegionalInput φ W hε E A hA (C ∘ Fin.castSucc) (fun i ↦ hC i.castSucc)
  refine ⟨measurable_screeningRegionalPrefix,?_⟩
  rw [Measure.map_map measurable_screeningRegionalPrefix hF,← h.map_eq,Measure.map_map hG h.measurable]
  rfl

def physicalRegionalScreeningPrefixReconstruction {m B : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (q : Fin (n+1) → ScreeningRadius)
    (C : Fin (n+1) → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) :
    ScreeningPotentialSection (ScreeningRegionalInput (n+1) × ScreeningRegionalInput (n+1)) :=
  (physicalRegionalScreeningReconstruction m hm hB strength ε counterterm
    (q ∘ Fin.castSucc) (C ∘ Fin.castSucc) (fun i ↦ hC i.castSucc)).reindex
      (Prod.map screeningRegionalPrefix screeningRegionalPrefix)
      (measurable_screeningRegionalPrefix.prodMap measurable_screeningRegionalPrefix)

set_option maxHeartbeats 1300000 in
theorem physicalScreeningPrefix_operator_eq_reconstruction
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (strength C₀ L : ℝ)
    (q : Fin (n+1) → ScreeningRadius) (E : Set UnitTorus) [Nonempty E]
    (A : Set UnitTorus) (hA : MeasurableSet A) (C : Fin (n+1) → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) :
    let U := physicalScreeningPrefixSection m hm
      (clampedScreeningInitial hB strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
    let V := physicalRegionalScreeningPrefixReconstruction hm hB strength ε C₀ q C hC
    ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      U.operator p = V.operator (screeningRegionalInput φ W hε E A hA C p,
        screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ) p) := by
  intro U V
  have hMP := measurePreserving_screeningLastPrefixView P L q
  have hEq := physicalScreening_operator_eq_reconstruction φ W m hm hB hε strength C₀ L
    (q ∘ Fin.castSucc) E A hA (C ∘ Fin.castSucc) (fun i ↦ hC i.castSucc)
  filter_upwards [hMP.quasiMeasurePreserving.ae hEq] with p hp
  dsimp only [U,V,physicalScreeningPrefixSection,physicalRegionalScreeningPrefixReconstruction]
  rw [ScreeningPotentialSection.operator_reindex,ScreeningPotentialSection.operator_reindex]
  exact hp

private theorem screeningScheduleInputReach_prefix_le (q : Fin (n+1) → ScreeningRadius) :
    screeningScheduleInputReach (q ∘ Fin.castSucc) ≤ screeningScheduleInputReach q := by
  unfold screeningScheduleInputReach
  rw [Fin.sum_univ_castSucc]
  exact le_add_of_nonneg_right (q (Fin.last n)).inputReach_nonneg

set_option maxHeartbeats 1300000 in
theorem physicalRegionalScreeningPrefixReconstruction_eq_on_ball
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (strength C₀ L : ℝ)
    (q : Fin (n+1) → ScreeningRadius) (z : UnitTorus) {R M : ℝ}
    (hReach : R+screeningScheduleInputReach q ≤ M)
    [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A)
    (hGauss : Metric.closedBall z (M+ε*φ.radius) ⊆ A)
    (C : Fin (n+1) → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (hMark : ∀ i, Metric.closedBall z M ⊆ C i) :
    let μ := physicalScreeningProductLaw P L q
    let E := Metric.closedBall z M
    let μ₀ := μ.map (screeningRegionalInput φ W hε E A hA C)
    let μ₁ := μ.map (screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ))
    let U := physicalRegionalScreeningPrefixReconstruction hm hB strength ε C₀ q C hC
    ∀ᵐ a ∂μ₀, ∀ᵐ b ∂μ₁, ∀ᵐ b' ∂μ₁, ∀ x ∈ Metric.closedBall z R,
      U.value ((a,b'),x) = U.value ((a,b),x) := by
  intro μ E μ₀ μ₁ U
  let q' := q ∘ Fin.castSucc
  let C' := C ∘ Fin.castSucc
  have hReach' : R+screeningScheduleInputReach q' ≤ M :=
    (add_le_add_left (screeningScheduleInputReach_prefix_le q) _).trans hReach
  have hMark' (i : Fin n) : Metric.closedBall z (R+screeningScheduleCentreReach q' i) ⊆ C' i :=
    (Metric.closedBall_subset_closedBall ((add_le_add_left (screeningScheduleCentreReach_le_inputReach q' i) _).trans
      hReach')).trans (hMark i.castSucc)
  have h := physicalRegionalScreeningReconstruction_eq_on_ball φ W m hm hB hε strength C₀ L q' z
    hReach' A hA hGauss C' (fun i ↦ hC i.castSucc) hMark'
  have hI := measurePreserving_screeningRegionalPrefix φ W hε E A hA L q C hC
  have hO := measurePreserving_screeningRegionalPrefix φ W hε E Aᶜ hA.compl L q
    (fun i ↦ (C i)ᶜ) (fun i ↦ (hC i).compl)
  filter_upwards [hI.quasiMeasurePreserving.ae h] with a ha
  filter_upwards [hO.quasiMeasurePreserving.ae ha] with b hb
  filter_upwards [hO.quasiMeasurePreserving.ae hb] with b' hb'
  exact hb'

set_option maxHeartbeats 1300000 in
theorem physicalRegionalScreeningPrefixReconstruction_ae_gap
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε ρ δ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hρ : 0 < ρ) (strength C₀ L : ℝ)
    (q : Fin (n+1) → ScreeningRadius) (E : Set UnitTorus) [Nonempty E]
    (A : Set UnitTorus) (hA : MeasurableSet A) (C : Fin (n+1) → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (hG :
      let U := physicalScreeningPrefixSection m hm
        (clampedScreeningInitial hB strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      ∀ᵐ p ∂physicalScreeningProductLaw P L q, physicalScreeningGapAt m hm hρ δ (U.operator p)) :
    let μ := physicalScreeningProductLaw P L q
    let μ₀ := μ.map (screeningRegionalInput φ W hε E A hA C)
    let μ₁ := μ.map (screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ))
    let V := physicalRegionalScreeningPrefixReconstruction hm hB strength ε C₀ q C hC
    ∀ᵐ p ∂μ₀.prod μ₁, physicalScreeningGapAt m hm hρ δ (V.operator p) := by
  intro μ μ₀ μ₁ V
  let I := screeningRegionalInput φ W hε E A hA C
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hI : Measurable I := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  have hLaw : μ.map (fun p ↦ (I p,O p)) = μ₀.prod μ₁ :=
    (indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hO.aemeasurable).mp
      (indepFun_screeningRegionalInput_compl φ W hε E A hA L q C hC)
  rw [← hLaw,ae_map_iff (hI.prodMk hO).aemeasurable (measurableSet_physicalScreeningGapAt hm hρ V)]
  filter_upwards [hG,physicalScreeningPrefix_operator_eq_reconstruction
    φ W hm hB hε strength C₀ L q E A hA C hC] with p hp hEq
  exact hEq ▸ hp

end FixedMass
