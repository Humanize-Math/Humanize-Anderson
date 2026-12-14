import FixedMass.ScreeningIndependentCells
import FixedMass.QuadraticTightnessNoiseHeat

/-! Independence of two groups of actual screening regions. Regions may
overlap within one group, while cross-group regions are disjoint. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass

namespace FixedMass
noncomputable section

local instance screeningIndependentClusters_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Restrict to the unions of the regions in each group and recover each
individual restriction by measurable postcomposition. -/
theorem whiteNoise_markedCandidateSchedule_grouped_indepFun
    {Ω I J : Type*} [MeasurableSpace Ω] [Countable I] [Countable J]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {U : I → Type*} {V : J → Type*} (f : ∀ i, U i → RealTorusL2) (g : ∀ j, V j → RealTorusL2)
    (A : I → Set UnitTorus) (B : J → Set UnitTorus) (hAB : ∀ i j, Disjoint (A i) (B j))
    (hf : ∀ i u, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ A i → f i u x = 0)
    (hg : ∀ j v, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ B j → g j v x = 0)
    {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (C : I → Fin n → Set UnitTorus) (D : J → Fin n → Set UnitTorus)
    (hC : ∀ i k, MeasurableSet (C i k)) (hD : ∀ j k, MeasurableSet (D j k))
    (hCD : ∀ i j k, Disjoint (C i k) (D j k)) :
    IndepFun
      (fun p : Ω × (Fin n → UnitTorusCandidate) ↦ fun i ↦
        ((fun u ↦ W.evaluate (f i u) p.1),
          (fun k ↦ restrictCandidates (C i k ×ˢ univ) (p.2 k))))
      (fun p : Ω × (Fin n → UnitTorusCandidate) ↦ fun j ↦
        ((fun v ↦ W.evaluate (g j v) p.1),
          (fun k ↦ restrictCandidates (D j k ×ˢ univ) (p.2 k))))
      (physicalScreeningProductLaw P L q) := by
  let A' := ⋃ i, A i
  let B' := ⋃ j, B j
  let C' (k : Fin n) := ⋃ i, C i k
  let D' (k : Fin n) := ⋃ j, D j k
  have hA'B' : Disjoint A' B' := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (hAB i j) hi hj
  have hC'D' (k : Fin n) : Disjoint (C' k) (D' k) := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (hCD i j k) hi hj
  let F (i : Sigma U) := f i.1 i.2
  let G (j : Sigma V) := g j.1 j.2
  have hF (i : Sigma U) : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ A' → F i x = 0 :=
    (hf i.1 i.2).mono fun _ hz hNot ↦ hz (fun hx ↦ hNot (mem_iUnion.mpr ⟨i.1, hx⟩))
  have hG (j : Sigma V) : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ B' → G j x = 0 :=
    (hg j.1 j.2).mono fun _ hz hNot ↦ hz (fun hx ↦ hNot (mem_iUnion.mpr ⟨j.1, hx⟩))
  have hInd := whiteNoise_markedCandidateSchedule_disjoint_regions W hA'B' F G hF hG L q C' D'
    (fun k ↦ MeasurableSet.iUnion (fun i ↦ hC i k))
    (fun k ↦ MeasurableSet.iUnion (fun j ↦ hD j k)) hC'D'
  let readF (p : (Sigma U → ℝ) × (Fin n → UnitTorusCandidate)) (i : I) :=
    (fun u : U i ↦ p.1 ⟨i, u⟩, fun k ↦ restrictCandidates (C i k ×ˢ univ) (p.2 k))
  let readG (p : (Sigma V → ℝ) × (Fin n → UnitTorusCandidate)) (j : J) :=
    (fun v : V j ↦ p.1 ⟨j, v⟩, fun k ↦ restrictCandidates (D j k ×ˢ univ) (p.2 k))
  have hReadF : Measurable readF := measurable_pi_lambda _ fun i ↦
    (measurable_pi_lambda _ fun u ↦ (measurable_pi_apply (⟨i, u⟩ : Sigma U)).comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun k ↦ (measurable_restrictCandidates ((hC i k).prod MeasurableSet.univ)).comp
        ((measurable_pi_apply k).comp measurable_snd))
  have hReadG : Measurable readG := measurable_pi_lambda _ fun j ↦
    (measurable_pi_lambda _ fun v ↦ (measurable_pi_apply (⟨j, v⟩ : Sigma V)).comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun k ↦ (measurable_restrictCandidates ((hD j k).prod MeasurableSet.univ)).comp
        ((measurable_pi_apply k).comp measurable_snd))
  convert hInd.comp hReadF hReadG using 1
  · funext p i
    refine Prod.ext rfl (funext fun k ↦ ?_)
    exact (restrictCandidates_of_subset
      (show C i k ×ˢ (univ : Set ℝ) ⊆ C' k ×ˢ univ from
        fun z hz ↦ ⟨mem_iUnion.mpr ⟨i, hz.1⟩, hz.2⟩) (p.2 k)).symm
  · funext p j
    refine Prod.ext rfl (funext fun k ↦ ?_)
    exact (restrictCandidates_of_subset
      (show D j k ×ˢ (univ : Set ℝ) ⊆ D' k ×ˢ univ from
        fun z hz ↦ ⟨mem_iUnion.mpr ⟨j, hz.1⟩, hz.2⟩) (p.2 k)).symm

/-- Recover the continuous regional samples and any additional Gaussian
probes from the two independent groups of white-noise data. -/
theorem indepFun_regionalScreeningInputs_grouped_with_probes
    {Ω I J : Type*} [MeasurableSpace Ω] [Countable I] [Countable J]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (x : I → UnitTorus) (y : J → UnitTorus) (M : I → ℝ) (N : J → ℝ)
    (hM : ∀ i, 0 ≤ M i) (hN : ∀ j, 0 ≤ N j)
    (hDis : ∀ i j, Disjoint (Metric.closedBall (x i) (M i + ε * φ.radius))
      (Metric.closedBall (y j) (N j + ε * φ.radius)))
    {U : I → Type*} {V : J → Type*} (f : ∀ i, U i → RealTorusL2) (g : ∀ j, V j → RealTorusL2)
    (hf : ∀ i u, ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall (x i) (M i + ε * φ.radius) → f i u z = 0)
    (hg : ∀ j v, ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall (y j) (N j + ε * φ.radius) → g j v z = 0)
    {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (C : I → Fin n → Set UnitTorus) (D : J → Fin n → Set UnitTorus)
    (hC : ∀ i k, MeasurableSet (C i k)) (hD : ∀ j k, MeasurableSet (D j k))
    (hCD : ∀ i j k, Disjoint (C i k) (D j k)) :
    IndepFun
      (fun p : Ω × (Fin n → UnitTorusCandidate) ↦ fun i ↦
        ((φ.regionalSample W ε (Metric.closedBall (x i) (M i)) p.1, fun u ↦ W.evaluate (f i u) p.1),
          fun k ↦ restrictCandidates (C i k ×ˢ univ) (p.2 k)))
      (fun p : Ω × (Fin n → UnitTorusCandidate) ↦ fun j ↦
        ((φ.regionalSample W ε (Metric.closedBall (y j) (N j)) p.1, fun v ↦ W.evaluate (g j v) p.1),
          fun k ↦ restrictCandidates (D j k ×ˢ univ) (p.2 k)))
      (physicalScreeningProductLaw P L q) := by
  let E (i : I) := Metric.closedBall (x i) (M i)
  let H (j : J) := Metric.closedBall (y j) (N j)
  letI : ∀ i, Nonempty (E i) := fun i ↦ ⟨⟨x i, Metric.mem_closedBall_self (hM i)⟩⟩
  letI : ∀ j, Nonempty (H j) := fun j ↦ ⟨⟨y j, Metric.mem_closedBall_self (hN j)⟩⟩
  letI : ∀ i, CompactSpace (E i) := fun _ ↦
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  letI : ∀ j, CompactSpace (H j) := fun _ ↦
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let F (i : I) : ℕ ⊕ U i → RealTorusL2 :=
    Sum.elim (fun k ↦ φ.test hε (TopologicalSpace.denseSeq (E i) k).1) (f i)
  let G (j : J) : ℕ ⊕ V j → RealTorusL2 :=
    Sum.elim (fun k ↦ φ.test hε (TopologicalSpace.denseSeq (H j) k).1) (g j)
  have hF (i : I) (a : ℕ ⊕ U i) : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall (x i) (M i + ε * φ.radius) → F i a z = 0 := by
    cases a with
    | inl k => exact φ.test_zero_outside_enlargedBall hε (x i) (M i) (TopologicalSpace.denseSeq (E i) k).2
    | inr u => exact hf i u
  have hG (j : J) (a : ℕ ⊕ V j) : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall (y j) (N j + ε * φ.radius) → G j a z = 0 := by
    cases a with
    | inl k => exact φ.test_zero_outside_enlargedBall hε (y j) (N j) (TopologicalSpace.denseSeq (H j) k).2
    | inr v => exact hg j v
  have hInd := whiteNoise_markedCandidateSchedule_grouped_indepFun W F G _ _ hDis hF hG L q C D hC hD hCD
  choose readE hReadE hVersionE using fun i ↦ φ.exists_regionalSample_from_dense_probes W hε (E i)
  choose readH hReadH hVersionH using fun j ↦ φ.exists_regionalSample_from_dense_probes W hε (H j)
  let readF (p : ∀ i, (ℕ ⊕ U i → ℝ) × (Fin n → UnitTorusCandidate)) (i : I) :=
    ((readE i (fun k ↦ (p i).1 (Sum.inl k)), fun u : U i ↦ (p i).1 (Sum.inr u)), (p i).2)
  let readG (p : ∀ j, (ℕ ⊕ V j → ℝ) × (Fin n → UnitTorusCandidate)) (j : J) :=
    ((readH j (fun k ↦ (p j).1 (Sum.inl k)), fun v : V j ↦ (p j).1 (Sum.inr v)), (p j).2)
  have hRF : Measurable readF := measurable_pi_lambda _ fun i ↦
    (((hReadE i).comp (measurable_pi_lambda _ fun k ↦ (measurable_pi_apply (Sum.inl k)).comp
      (measurable_fst.comp (measurable_pi_apply i)))).prodMk
      (measurable_pi_lambda _ fun u ↦ (measurable_pi_apply (Sum.inr u)).comp
        (measurable_fst.comp (measurable_pi_apply i)))).prodMk
      (measurable_snd.comp (measurable_pi_apply i))
  have hRG : Measurable readG := measurable_pi_lambda _ fun j ↦
    (((hReadH j).comp (measurable_pi_lambda _ fun k ↦ (measurable_pi_apply (Sum.inl k)).comp
      (measurable_fst.comp (measurable_pi_apply j)))).prodMk
      (measurable_pi_lambda _ fun v ↦ (measurable_pi_apply (Sum.inr v)).comp
        (measurable_fst.comp (measurable_pi_apply j)))).prodMk
      (measurable_snd.comp (measurable_pi_apply j))
  have hE := ae_all_iff.mpr hVersionE
  have hH := ae_all_iff.mpr hVersionH
  have hELift := (Measure.quasiMeasurePreserving_fst
    (μ := P) (ν := Measure.pi fun k ↦ poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L))).ae hE
  have hHLift := (Measure.quasiMeasurePreserving_fst
    (μ := P) (ν := Measure.pi fun k ↦ poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L))).ae hH
  apply (hInd.comp hRF hRG).congr
  · filter_upwards [hELift] with p hp
    exact funext fun i ↦ Prod.ext (Prod.ext (hp i) rfl) rfl
  · filter_upwards [hHLift] with p hp
    exact funext fun j ↦ Prod.ext (Prod.ext (hp j) rfl) rfl

/-- Actual local screened-potential views and the extra noise probes are
independent across groups, even with overlaps within groups. -/
theorem indepFun_physicalScreeningOnProduct_grouped_localViews_with_probes
    {Ω I J : Type*} [MeasurableSpace Ω] [Countable I] [Countable J]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (x : I → UnitTorus) (y : J → UnitTorus) (R M : I → ℝ) (S N : J → ℝ)
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, 0 ≤ S j)
    (hRM : ∀ i, R i + screeningScheduleInputReach q ≤ M i)
    (hSN : ∀ j, S j + screeningScheduleInputReach q ≤ N j)
    (hDis : ∀ i j, Disjoint (Metric.closedBall (x i) (M i + ε * φ.radius))
      (Metric.closedBall (y j) (N j + ε * φ.radius)))
    {U : I → Type*} {V : J → Type*} (f : ∀ i, U i → RealTorusL2) (g : ∀ j, V j → RealTorusL2)
    (hf : ∀ i u, ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall (x i) (M i + ε * φ.radius) → f i u z = 0)
    (hg : ∀ j v, ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall (y j) (N j + ε * φ.radius) → g j v z = 0)
    (C : I → Fin n → Set UnitTorus) (D : J → Fin n → Set UnitTorus)
    (hC : ∀ i k, MeasurableSet (C i k)) (hD : ∀ j k, MeasurableSet (D j k))
    (hCR : ∀ i k, Metric.closedBall (x i) (R i + screeningScheduleCentreReach q k) ⊆ C i k)
    (hDS : ∀ j k, Metric.closedBall (y j) (S j + screeningScheduleCentreReach q k) ⊆ D j k)
    (hCD : ∀ i j k, Disjoint (C i k) (D j k)) :
    let A := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)) q
    IndepFun
      (fun p ↦ fun i ↦ ((fun z : Metric.closedBall (x i) (R i) ↦ A.value (p, z.1)),
        fun u ↦ W.evaluate (f i u) p.1))
      (fun p ↦ fun j ↦ ((fun z : Metric.closedBall (y j) (S j) ↦ A.value (p, z.1)),
        fun v ↦ W.evaluate (g j v) p.1))
      (physicalScreeningProductLaw P L q) := by
  intro A
  have hReach : 0 ≤ screeningScheduleInputReach q :=
    Finset.sum_nonneg fun k _ ↦ (q k).inputReach_nonneg
  have hM (i : I) := (add_nonneg (hR i) hReach).trans (hRM i)
  have hN (j : J) := (add_nonneg (hS j) hReach).trans (hSN j)
  let E (i : I) := Metric.closedBall (x i) (M i)
  let H (j : J) := Metric.closedBall (y j) (N j)
  letI : ∀ i, Nonempty (E i) := fun i ↦ ⟨⟨x i, Metric.mem_closedBall_self (hM i)⟩⟩
  letI : ∀ j, Nonempty (H j) := fun j ↦ ⟨⟨y j, Metric.mem_closedBall_self (hN j)⟩⟩
  letI : ∀ i, CompactSpace (E i) := fun _ ↦
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  letI : ∀ j, CompactSpace (H j) := fun _ ↦
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let initial := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
  let initialE (i : I) := regionalClampedScreeningInitial hB strength ε counterterm (E i)
    Metric.isClosed_closedBall.measurableSet
  let initialH (j : J) := regionalClampedScreeningInitial hB strength ε counterterm (H j)
    Metric.isClosed_closedBall.measurableSet
  let FE (p : ∀ i, (RegionalNoiseSample (E i) × (U i → ℝ)) × (Fin n → UnitTorusCandidate)) (i : I) :=
    ((fun z : Metric.closedBall (x i) (R i) ↦
      (physicalScreeningOnProduct m hm (initialE i) q).value (((p i).1.1, (p i).2), z.1)), (p i).1.2)
  let FH (p : ∀ j, (RegionalNoiseSample (H j) × (V j → ℝ)) × (Fin n → UnitTorusCandidate)) (j : J) :=
    ((fun z : Metric.closedBall (y j) (S j) ↦
      (physicalScreeningOnProduct m hm (initialH j) q).value (((p j).1.1, (p j).2), z.1)), (p j).1.2)
  have hFE : Measurable FE := measurable_pi_lambda _ fun i ↦
    (measurable_pi_lambda _ fun z : Metric.closedBall (x i) (R i) ↦
      (physicalScreeningOnProduct m hm (initialE i) q).measurable_value.comp
      ((((measurable_fst.comp measurable_fst).prodMk measurable_snd).comp (measurable_pi_apply i)).prodMk
        (measurable_const (a := z.1)))).prodMk ((measurable_snd.comp measurable_fst).comp (measurable_pi_apply i))
  have hFH : Measurable FH := measurable_pi_lambda _ fun j ↦
    (measurable_pi_lambda _ fun z : Metric.closedBall (y j) (S j) ↦
      (physicalScreeningOnProduct m hm (initialH j) q).measurable_value.comp
      ((((measurable_fst.comp measurable_fst).prodMk measurable_snd).comp (measurable_pi_apply j)).prodMk
        (measurable_const (a := z.1)))).prodMk ((measurable_snd.comp measurable_fst).comp (measurable_pi_apply j))
  have hInd := indepFun_regionalScreeningInputs_grouped_with_probes φ W hε x y M N hM hN hDis
    f g hf hg L q C D hC hD hCD
  convert hInd.comp hFE hFH using 1
  · funext p i
    refine Prod.ext (funext fun z ↦ ?_) rfl
    exact physicalScreeningOnProduct_eq_regionalByScale m hm initial (initialE i) q p
      (φ.regionalSample W ε (E i) p.1) (x i) (R i) (C i) (hCR i)
      (fun a ha ↦ (regionalClampedScreeningInitial_eq_of_mem φ W hB strength ε counterterm
        (E i) Metric.isClosed_closedBall.measurableSet p.1
        (Metric.closedBall_subset_closedBall (hRM i) ha)).symm) z.1 z.2
  · funext p j
    refine Prod.ext (funext fun z ↦ ?_) rfl
    exact physicalScreeningOnProduct_eq_regionalByScale m hm initial (initialH j) q p
      (φ.regionalSample W ε (H j) p.1) (y j) (S j) (D j) (hDS j)
      (fun a ha ↦ (regionalClampedScreeningInitial_eq_of_mem φ W hB strength ε counterterm
        (H j) Metric.isClosed_closedBall.measurableSet p.1
        (Metric.closedBall_subset_closedBall (hSN j) ha)).symm) z.1 z.2

/-- The literal rescaled microscopic-noise slot after localization of
both heat factors. -/
def localizedRescaledNoiseSlot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε strength : ℝ) {t : ℝ} (ht : 0 < t) (x y : UnitTorus) (N : ℝ) (ω : Ω) : ℝ :=
  (t ^ 3 * coupling strength ε) * ∫ z, unitLocalizedHeatNoiseTest ht x y N z * (φ.sample W ε ω z).re

/-- In the actual screened product space, the two groups of local
screened views and localized Z slots are independent. -/
theorem indepFun_physicalScreeningOnProduct_grouped_localViews_with_localizedNoise
    {Ω I J : Type*} [MeasurableSpace Ω] [Countable I] [Countable J]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε t : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (ht : 0 < t)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (x u : I → UnitTorus) (y v : J → UnitTorus) (R M D₁ : I → ℝ) (S N D₂ : J → ℝ)
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, 0 ≤ S j)
    (hRM : ∀ i, R i + screeningScheduleInputReach q ≤ M i)
    (hSN : ∀ j, S j + screeningScheduleInputReach q ≤ N j)
    (hDM : ∀ i, (D₁ i + 1) * Real.sqrt t ≤ M i)
    (hDN : ∀ j, (D₂ j + 1) * Real.sqrt t ≤ N j)
    (hDis : ∀ i j, Disjoint (Metric.closedBall (x i) (M i + ε * φ.radius))
      (Metric.closedBall (y j) (N j + ε * φ.radius))) :
    let A := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)) q
    IndepFun
      (fun p ↦ fun i ↦ ((fun z : Metric.closedBall (x i) (R i) ↦ A.value (p, z.1)),
        localizedRescaledNoiseSlot φ W ε strength ht (x i) (u i) (D₁ i) p.1))
      (fun p ↦ fun j ↦ ((fun z : Metric.closedBall (y j) (S j) ↦ A.value (p, z.1)),
        localizedRescaledNoiseSlot φ W ε strength ht (y j) (v j) (D₂ j) p.1))
      (physicalScreeningProductLaw P L q) := by
  intro A
  let f (i : I) := unitLocalizedHeatNoiseTest ht (x i) (u i) (D₁ i)
  let g (j : J) := unitLocalizedHeatNoiseTest ht (y j) (v j) (D₂ j)
  let F (i : I) (_ : Unit) : RealTorusL2 := ∫ z, f i z • φ.test hε z
  let G (j : J) (_ : Unit) : RealTorusL2 := ∫ z, g j z • φ.test hε z
  have hF (i : I) (a : Unit) : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall (x i) (M i + ε * φ.radius) → F i a z = 0 :=
    (ae_localizedHeatNoiseTest_zero_outside_enlargedBall φ hε ht (x i) (u i) (D₁ i)).mono
      fun z hz hOut ↦ hz (fun hIn ↦ hOut (Metric.closedBall_subset_closedBall
        (add_le_add_right (hDM i) _) hIn))
  have hG (j : J) (a : Unit) : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall (y j) (N j + ε * φ.radius) → G j a z = 0 :=
    (ae_localizedHeatNoiseTest_zero_outside_enlargedBall φ hε ht (y j) (v j) (D₂ j)).mono
      fun z hz hOut ↦ hz (fun hIn ↦ hOut (Metric.closedBall_subset_closedBall
        (add_le_add_right (hDN j) _) hIn))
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
  have hInd := indepFun_physicalScreeningOnProduct_grouped_localViews_with_probes φ W m hm hB hε
    strength counterterm L q x y R M S N hR hS hRM hSN hDis F G hF hG C D
    (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet) (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)
    (fun _ _ ↦ Subset.rfl) (fun _ _ ↦ Subset.rfl) hCD
  let scale := t ^ 3 * coupling strength ε
  let readF (p : ∀ i, (Metric.closedBall (x i) (R i) → ℝ) × (Unit → ℝ)) (i : I) :=
    ((p i).1, scale * (p i).2 ())
  let readG (p : ∀ j, (Metric.closedBall (y j) (S j) → ℝ) × (Unit → ℝ)) (j : J) :=
    ((p j).1, scale * (p j).2 ())
  have hrF : Measurable readF := measurable_pi_lambda _ fun i ↦
    (measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_const.mul ((measurable_pi_apply ()).comp (measurable_snd.comp (measurable_pi_apply i))))
  have hrG : Measurable readG := measurable_pi_lambda _ fun j ↦
    (measurable_fst.comp (measurable_pi_apply j)).prodMk
      (measurable_const.mul ((measurable_pi_apply ()).comp (measurable_snd.comp (measurable_pi_apply j))))
  have hAEF (i : I) : (fun ω ↦ scale * W.evaluate (F i ()) ω) =ᵐ[P]
      localizedRescaledNoiseSlot φ W ε strength ht (x i) (u i) (D₁ i) :=
    (ae_integral_mollified_actual_noise_test W φ hε (f i)).symm.mono fun _ h ↦ congrArg (scale * ·) h
  have hAEG (j : J) : (fun ω ↦ scale * W.evaluate (G j ()) ω) =ᵐ[P]
      localizedRescaledNoiseSlot φ W ε strength ht (y j) (v j) (D₂ j) :=
    (ae_integral_mollified_actual_noise_test W φ hε (g j)).symm.mono fun _ h ↦ congrArg (scale * ·) h
  have hFLift := (Measure.quasiMeasurePreserving_fst
    (μ := P) (ν := Measure.pi fun k ↦ poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L))).ae
      (ae_all_iff.mpr hAEF)
  have hGLift := (Measure.quasiMeasurePreserving_fst
    (μ := P) (ν := Measure.pi fun k ↦ poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L))).ae
      (ae_all_iff.mpr hAEG)
  apply (hInd.comp hrF hrG).congr
  · filter_upwards [hFLift] with p hp
    exact funext fun i ↦ Prod.ext rfl (hp i)
  · filter_upwards [hGLift] with p hp
    exact funext fun j ↦ Prod.ext rfl (hp j)

end
end FixedMass
