import FixedMass.PhysicalScreeningHistory

/-! Separate counts, centres and fresh marks for the actual Poisson configurations. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

private def markedCandidatePairEquiv (n : ℕ) :
    ((Fin n → UnitTorus) × (Fin n → ℝ)) ≃ᵐ (Fin n → UnitTorus × ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow UnitTorus ℝ (Fin n)).symm

private theorem measurePreserving_markedCandidatePairEquiv (n : ℕ) :
    MeasurePreserving (markedCandidatePairEquiv n)
      ((Measure.pi fun _ : Fin n ↦ (volume : Measure UnitTorus)).prod
        (Measure.pi fun _ : Fin n ↦ ActivationDecisionTree.uniformMark))
      (Measure.pi fun _ : Fin n ↦ unitTorusMarkedCentreLaw) := by
  unfold unitTorusMarkedCentreLaw markedCandidatePairEquiv
  exact (measurePreserving_arrowProdEquivProdArrow UnitTorus ℝ (Fin n)
    (fun _ ↦ (volume : Measure UnitTorus)) (fun _ ↦ ActivationDecisionTree.uniformMark)).symm _

/-- Conditioning one physical Poisson stage on its count and locations
leaves exactly the independent uniform marks used by finite-history IBP. -/
theorem lintegral_unitTorusMarkedCandidates_counts_centres_marks (r : ℝ≥0)
    (F : UnitTorusCandidate → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F w ∂poissonCandidates unitTorusMarkedCentreLaw r) =
      ∑' n, (poissonPMF r n) * ∫⁻ c : Fin n → UnitTorus,
        ∫⁻ u : Fin n → ℝ, F (candidateMk n (fun i ↦ (c i, u i)))
          ∂Measure.pi (fun _ : Fin n ↦ ActivationDecisionTree.uniformMark)
        ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure UnitTorus)) := by
  rw [poissonCandidates, lintegral_sum_measure]
  apply tsum_congr
  intro n
  have h := measurePreserving_markedCandidatePairEquiv n
  have hMeas := hF.comp (measurable_candidate_mk n)
  rw [lintegral_smul_measure, lintegral_map hF (measurable_candidate_mk n)]
  change (poissonPMF r n) • (∫⁻ u, (F ∘ candidateMk n) u ∂Measure.pi (fun _ : Fin n ↦ unitTorusMarkedCentreLaw)) = _
  rw [← h.lintegral_comp hMeas]
  simp only [smul_eq_mul]
  congr 1
  exact lintegral_prod _ (hMeas.comp h.measurable).aemeasurable

theorem integral_unitTorusMarkedCandidates_counts_centres_marks (r : ℝ≥0)
    (F : UnitTorusCandidate → ℝ) (hF : Measurable F) (hI : Integrable F (poissonCandidates unitTorusMarkedCentreLaw r))
    (hr : 0 < r) :
    (∫ w, F w ∂poissonCandidates unitTorusMarkedCentreLaw r) =
      ∑' n, poissonPMFReal r n * ∫ c : Fin n → UnitTorus,
        ∫ u : Fin n → ℝ, F (candidateMk n (fun i ↦ (c i, u i)))
          ∂Measure.pi (fun _ : Fin n ↦ ActivationDecisionTree.uniformMark)
        ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure UnitTorus)) := by
  rw [poissonCandidates, integral_sum_measure hI]
  apply tsum_congr
  intro n
  let e := markedCandidatePairEquiv n
  have h := measurePreserving_markedCandidatePairEquiv n
  have hMeas := hF.comp (measurable_candidate_mk n)
  let ν := Measure.pi (fun _ : Fin n ↦ unitTorusMarkedCentreLaw)
  have hPMF : (poissonPMF r n : ℝ≥0∞) ≠ 0 := by
    have hp : 0 < poissonPMFReal r n := by
      unfold poissonPMFReal
      positivity
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have hJ : Integrable F (ν.map (candidateMk n)) := by
    have hTerm : Integrable F (poissonPMF r n • ν.map (candidateMk n)) :=
      hI.mono_measure (Measure.le_sum _ n)
    exact (integrable_smul_measure hPMF ((poissonPMF r).apply_ne_top n)).mp hTerm
  have hN : Integrable (fun u ↦ F (candidateMk n u)) ν :=
    (integrable_map_measure hF.aestronglyMeasurable (measurable_candidate_mk n).aemeasurable).mp hJ
  have hE := h.integrable_comp hMeas.aestronglyMeasurable |>.mpr hN
  rw [integral_smul_measure, integral_map (measurable_candidate_mk n).aemeasurable hF.aestronglyMeasurable]
  change ((poissonPMF r n).toReal) • (∫ u, (F ∘ candidateMk n) u ∂ν) = _
  rw [← h.integral_comp e.measurableEmbedding (F ∘ candidateMk n)]
  change (ENNReal.ofReal (poissonPMFReal r n)).toReal * _ = _
  rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg]
  congr 1
  exact integral_prod _ hE

def screeningLocationEndpointMarks : (ss : List ScreeningLocationStage) →
    ScreeningLocationHistory ss → ScreeningLocationMarks ss
  | [], _ => ()
  | _ :: ss, b => ((fun i ↦ if b.1 i then 0 else 1), screeningLocationEndpointMarks ss b.2)

def screeningLocationAllMarksInUnitInterval : (ss : List ScreeningLocationStage) →
    ScreeningLocationMarks ss → Prop
  | [], _ => True
  | _ :: ss, u => (∀ i, u.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ screeningLocationAllMarksInUnitInterval ss u.2

theorem screeningLocationEndpointMarks_in_unitInterval
    (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss) :
    screeningLocationAllMarksInUnitInterval ss (screeningLocationEndpointMarks ss b) := by
  induction ss with
  | nil => trivial
  | cons s ss ih =>
    change (∀ i : Fin s.count, (if b.1 i then (0 : ℝ) else 1) ∈ Set.Icc 0 1) ∧
      screeningLocationAllMarksInUnitInterval ss (screeningLocationEndpointMarks ss b.2)
    exact ⟨fun i ↦ by cases h : b.1 i <;> simp [h], ih b.2⟩

private theorem activationPattern_endpointMarks_of_posWeight {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (s : ScreeningLocationStage) (U : ScreeningPotentialSection Ω) (ω : Ω)
    (b : Fin s.count → Bool) (hb : s.activationWeight m hm U ω b ≠ 0) :
    s.activePattern m hm U ω (fun i ↦ if b i then 0 else 1) = b := by
  classical
  funext i
  let p (i : Fin s.count) := activationProbability s.radius.delta (screeningEnergy m hm s.radius U ω (s.centre i))
  let d (i : Fin s.count) := if b i then p i else 1 - p i
  have hD (i : Fin s.count) : d i ≠ 0 := by
    intro hd
    apply hb
    change (∏ j, d j) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) hd
  change decide ((if b i then (0 : ℝ) else 1) ≤ p i) = b i
  cases hi : b i
  · have hLT : p i < 1 := lt_of_le_of_ne (activationProfile_le_one _ : p i ≤ 1) (fun h ↦
      hD i (by simp [d, hi, h]))
    simp [hi, not_le.mpr hLT]
  · have hp : 0 ≤ p i := activationProfile_nonneg _
    simp [hi, hp]

/-- Every branch used in the Gaussian history score is physically
realizable by valid fresh marks, even at deterministic activation endpoints. -/
theorem realizedScreeningLocationHistory_endpointMarks_of_posWeight {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (ω : Ω) (ss : List ScreeningLocationStage)
    (U : ScreeningPotentialSection Ω) (b : ScreeningLocationHistory ss)
    (hb : screeningLocationHistoryWeight m hm ω ss U b ≠ 0) :
    realizedScreeningLocationHistory m hm ω ss U (screeningLocationEndpointMarks ss b) = b := by
  induction ss generalizing U with
  | nil =>
    change Unit at b
    cases b
    rfl
  | cons s ss ih =>
    let c := s.activePattern m hm U ω (fun i ↦ if b.1 i then 0 else 1)
    change (c, realizedScreeningLocationHistory m hm ω ss (U.advanceFixedPattern m hm s c)
      (screeningLocationEndpointMarks ss b.2)) = b
    change s.activationWeight m hm U ω b.1 *
      screeningLocationHistoryWeight m hm ω ss (U.advanceFixedPattern m hm s b.1) b.2 ≠ 0 at hb
    exact Prod.ext (activationPattern_endpointMarks_of_posWeight m hm s U ω b.1 (left_ne_zero_of_mul hb))
      (by rw [show c = b.1 from activationPattern_endpointMarks_of_posWeight m hm s U ω b.1 (left_ne_zero_of_mul hb)]
          exact ih _ _ (right_ne_zero_of_mul hb))

theorem screeningLocationHistory_operator_eq_endpointMarks_of_posWeight {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (ω : Ω) (ss : List ScreeningLocationStage)
    (U : ScreeningPotentialSection Ω) (b : ScreeningLocationHistory ss)
    (hb : screeningLocationHistoryWeight m hm ω ss U b ≠ 0) :
    (physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)).operator ω =
      (physicalScreeningPath m hm U (screeningLocationMarkedSteps ss (screeningLocationEndpointMarks ss b))).operator ω := by
  rw [screeningLocationMarkedSteps_operator_eq_realizedHistory,
    realizedScreeningLocationHistory_endpointMarks_of_posWeight m hm ω ss U b hb]

theorem ae_screeningLocationHistoryWeight_realized_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (ω : Ω) (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection Ω) :
    ∀ᵐ u ∂screeningLocationMarksMeasure ss, screeningLocationHistoryWeight m hm ω ss U
      (realizedScreeningLocationHistory m hm ω ss U u) ≠ 0 := by
  have h (b : ScreeningLocationHistory ss) : ∀ᵐ u ∂screeningLocationMarksMeasure ss,
      realizedScreeningLocationHistory m hm ω ss U u = b → screeningLocationHistoryWeight m hm ω ss U b ≠ 0 := by
    by_cases hw : screeningLocationHistoryWeight m hm ω ss U b = 0
    · have hNull : screeningLocationMarksMeasure ss {u | realizedScreeningLocationHistory m hm ω ss U u = b} = 0 := by
        rw [measure_screeningLocationHistoryFiber, hw, ENNReal.ofReal_zero]
      have hNot : ∀ᵐ u ∂screeningLocationMarksMeasure ss, realizedScreeningLocationHistory m hm ω ss U u ≠ b :=
        ae_iff.mpr (by simpa only [not_not] using hNull)
      exact hNot.mono fun _ h' hu ↦ (h' hu).elim
    · exact ae_of_all _ fun _ _ ↦ hw
  exact (ae_all_iff.mpr h).mono fun u hu ↦ hu _ rfl

def screeningLocationMarksAt : (ss : List ScreeningLocationStage) → ScreeningLocationMarks ss →
    (i : Fin ss.length) → Fin (ss.get i).count → ℝ
  | [], _, i => i.elim0
  | s :: ss, u, i => Fin.cases (motive := fun i ↦ Fin ((s :: ss).get i).count → ℝ)
      u.1 (fun j ↦ screeningLocationMarksAt ss u.2 j) i

theorem screeningLocationMarksAt_mem_unitInterval (ss : List ScreeningLocationStage)
    (u : ScreeningLocationMarks ss) (h : screeningLocationAllMarksInUnitInterval ss u)
    (i : Fin ss.length) (j : Fin (ss.get i).count) : screeningLocationMarksAt ss u i j ∈ Set.Icc (0 : ℝ) 1 := by
  induction ss with
  | nil => exact i.elim0
  | cons s ss ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) i j
    · exact h.1
    · exact ih u.2 h.2 i

theorem screeningLocationMarkedSteps_eq_ofFn {Ω : Type*} [MeasurableSpace Ω]
    (ss : List ScreeningLocationStage) (u : ScreeningLocationMarks ss) :
    (screeningLocationMarkedSteps ss u : List (ScreeningStep Ω)) =
      List.ofFn (fun i : Fin ss.length ↦
        ⟨(ss.get i).radius, fun _ ↦ (ss.get i).marked (screeningLocationMarksAt ss u i), measurable_const⟩) := by
  induction ss with
  | nil => simp [screeningLocationMarkedSteps]
  | cons s ss ih =>
    change (screeningLocationMarkedSteps (s :: ss) u : List (ScreeningStep Ω)) =
      List.ofFn (fun i : Fin (ss.length + 1) ↦
        ⟨((s :: ss).get i).radius, fun _ ↦ ((s :: ss).get i).marked (screeningLocationMarksAt (s :: ss) u i),
          measurable_const⟩)
    rw [List.ofFn_succ]
    change (⟨s.radius, fun _ ↦ s.marked u.1, measurable_const⟩ :: screeningLocationMarkedSteps ss u.2) =
      (⟨s.radius, fun _ ↦ s.marked u.1, measurable_const⟩ :: List.ofFn _)
    rw [ih]
    congr 1

/-- The nested fresh-mark law of a fixed history is the usual independent
product of marks indexed by stage and candidate. -/
theorem measurePreserving_screeningLocationMarksAt (ss : List ScreeningLocationStage) :
    MeasurePreserving (screeningLocationMarksAt ss) (screeningLocationMarksMeasure ss)
      (Measure.pi fun i : Fin ss.length ↦
        Measure.pi fun _ : Fin (ss.get i).count ↦ ActivationDecisionTree.uniformMark) := by
  induction ss with
  | nil =>
    letI : IsEmpty (Fin ([] : List ScreeningLocationStage).length) := inferInstanceAs (IsEmpty (Fin 0))
    have hM : Measurable (screeningLocationMarksAt []) := measurable_pi_lambda _ fun i ↦ i.elim0
    refine ⟨hM, ?_⟩
    change (Measure.dirac ()).map (screeningLocationMarksAt []) = _
    rw [Measure.map_dirac hM, Measure.pi_of_empty _ (screeningLocationMarksAt [] ())]
  | cons s ss ih =>
    let M := Measure.pi fun _ : Fin s.count ↦ ActivationDecisionTree.uniformMark
    let N := Measure.pi fun i : Fin ss.length ↦ Measure.pi fun _ : Fin (ss.get i).count ↦ ActivationDecisionTree.uniformMark
    let G (i : Fin (ss.length + 1)) := Fin ((s :: ss).get i).count → ℝ
    let ν (i : Fin (ss.length + 1)) : Measure (G i) :=
      Measure.pi fun _ : Fin ((s :: ss).get i).count ↦ ActivationDecisionTree.uniformMark
    letI : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ Measure.pi.instIsProbabilityMeasure _
    let e := MeasurableEquiv.piFinSuccAbove G (0 : Fin (ss.length + 1))
    have he : MeasurePreserving e.symm (M.prod N) (Measure.pi ν) := by
      simpa only [e, M, N, ν, Fin.succAbove_zero, List.get_cons_succ] using
        (measurePreserving_piFinSuccAbove ν (0 : Fin (ss.length + 1))).symm _
    have hProd : MeasurePreserving (Prod.map id (screeningLocationMarksAt ss))
        (M.prod (screeningLocationMarksMeasure ss)) (M.prod N) := by
      refine ⟨measurable_id.prodMap ih.measurable, ?_⟩
      rw [← Measure.map_prod_map _ _ measurable_id ih.measurable, Measure.map_id, ih.map_eq]
    have hF : screeningLocationMarksAt (s :: ss) = e.symm ∘ Prod.map id (screeningLocationMarksAt ss) := by
      funext u i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [screeningLocationMarksAt, e, MeasurableEquiv.piFinSuccAbove]
      · simp [screeningLocationMarksAt, e, MeasurableEquiv.piFinSuccAbove]
    rw [hF]
    exact he.comp hProd

end
end FixedMass
