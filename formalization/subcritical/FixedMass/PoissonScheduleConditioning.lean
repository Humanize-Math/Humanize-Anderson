import FixedMass.PhysicalScreeningHistoryLaw

/-! Separate counts and the location–mark arrays throughout a finite Poisson schedule. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

private def finCountConsEquiv (n : ℕ) : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, fun i ↦ v i.succ)
  left_inv := fun _ ↦ rfl
  right_inv := by
    intro v
    funext i
    refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl

private theorem tsum_fin_count_product {n : ℕ} (a : Fin n → ℕ → ℝ≥0∞) :
    (∑' v : Fin n → ℕ, ∏ i : Fin n, a i (v i)) = ∏ i : Fin n, ∑' k, a i k := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := finCountConsEquiv n
    rw [← e.tsum_eq (fun v ↦ ∏ i, a i (v i))]
    rw [ENNReal.tsum_prod', Fin.prod_univ_succ]
    have hProd (x : ℕ) (u : Fin n → ℕ) : (∏ i : Fin (n + 1), a i (e (x,u) i)) =
        a 0 x * ∏ i : Fin n, a i.succ (u i) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hProd, ENNReal.tsum_mul_left, ih (fun i ↦ a i.succ), ENNReal.tsum_mul_right]

private theorem measure_pi_countable_fibers {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Fin n → ℕ → Measure X) [∀ i k, SigmaFinite (μ i k)]
    [∀ i, SigmaFinite (Measure.sum (μ i))] :
    (Measure.pi fun i ↦ Measure.sum (μ i)) =
      Measure.sum fun k : Fin n → ℕ ↦ Measure.pi fun i ↦ μ i (k i) := by
  apply Measure.pi_eq
  intro S hS
  rw [Measure.sum_apply _ (MeasurableSet.pi Set.countable_univ fun i _ ↦ hS i)]
  simp_rw [Measure.pi_pi, Measure.sum_apply _ (hS _)]
  exact tsum_fin_count_product fun i k ↦ μ i k (S i)

def unitTorusPoissonScheduleAtCountsWithMarks {Z : Type*} {n : ℕ} (counts : Fin n → ℕ)
    (centres : ∀ i, Fin (counts i) → UnitTorus) (marks : ∀ i, Fin (counts i) → Z) :
    Fin n → CandidateConfiguration (UnitTorus × Z) := fun i ↦
  candidateMk (counts i) (fun j ↦ (centres i j,marks i j))

theorem measurable_unitTorusPoissonScheduleAtCountsWithMarks
    {Z : Type*} [MeasurableSpace Z] {n : ℕ} (counts : Fin n → ℕ) :
    Measurable (fun p : (∀ i, Fin (counts i) → UnitTorus) × (∀ i, Fin (counts i) → Z) ↦
      unitTorusPoissonScheduleAtCountsWithMarks counts p.1 p.2) :=
  measurable_pi_lambda _ fun i ↦ (measurable_candidate_mk _).comp (measurable_pi_lambda _ fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)))

def unitTorusPoissonScheduleAtCounts {n : ℕ} (counts : Fin n → ℕ)
    (centres : ∀ i, Fin (counts i) → UnitTorus) (marks : ∀ i, Fin (counts i) → ℝ) :
    Fin n → UnitTorusCandidate :=
  unitTorusPoissonScheduleAtCountsWithMarks counts centres marks

theorem measurable_unitTorusPoissonScheduleAtCounts {n : ℕ} (counts : Fin n → ℕ) :
    Measurable (fun p : (∀ i, Fin (counts i) → UnitTorus) × (∀ i, Fin (counts i) → ℝ) ↦
      unitTorusPoissonScheduleAtCounts counts p.1 p.2) :=
  measurable_unitTorusPoissonScheduleAtCountsWithMarks counts

private def candidateCountFibre {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) (r : Fin n → ℝ≥0) (i : Fin n) (k : ℕ) : Measure (CandidateConfiguration X) :=
  poissonPMF (r i) k • (Measure.pi fun _ : Fin k ↦ μ).map (candidateMk k)

private theorem measure_pi_poissonCandidates_counted_fibers
    {X : Type*} [MeasurableSpace X] {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (r : Fin n → ℝ≥0) :
    (Measure.pi fun i ↦ poissonCandidates μ (r i)) =
      Measure.sum fun k : Fin n → ℕ ↦ Measure.pi fun i ↦ candidateCountFibre μ r i (k i) := by
  letI : ∀ i k, IsFiniteMeasure (candidateCountFibre μ r i k) := fun i k ↦ by
    refine ⟨?_⟩
    rw [candidateCountFibre, Measure.smul_apply,
      Measure.map_apply (measurable_candidate_mk k) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, smul_eq_mul, mul_one]
    exact ((poissonPMF (r i)).apply_ne_top k).lt_top
  letI : ∀ i k, SigmaFinite (candidateCountFibre μ r i k) := fun _ _ ↦ inferInstance
  letI : ∀ i, SigmaFinite (Measure.sum (candidateCountFibre μ r i)) := fun i ↦ by
    change SigmaFinite (poissonCandidates μ (r i))
    infer_instance
  exact measure_pi_countable_fibers (candidateCountFibre μ r)

def poissonConditioningDepSplitEquiv {I : Type*} (A B : I → Type*) [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] : ((i : I) → A i × B i) ≃ᵐ ((∀ i, A i) × (∀ i, B i)) where
  toFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  invFun x := fun i ↦ (x.1 i, x.2 i)
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun :=
    (measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i).fst).prodMk
      (measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i).snd)
  measurable_invFun := measurable_pi_lambda _ fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

theorem measurePreserving_poissonConditioningDepSplitEquiv {I : Type*} [Fintype I] {A B : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (poissonConditioningDepSplitEquiv A B) (Measure.pi fun i ↦ (μ i).prod (ν i))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
  refine ⟨(poissonConditioningDepSplitEquiv A B).measurable, ?_⟩
  refine (Measure.FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((Measure.FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn).prod
    (Measure.FiniteSpanningSetsIn.pi fun i ↦ (ν i).toFiniteSpanningSetsIn)) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (Measure.FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn).isCountablySpanning
    · exact (Measure.FiniteSpanningSetsIn.pi fun i ↦ (ν i).toFiniteSpanningSetsIn).isCountablySpanning
  · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
    rw [MeasurableEquiv.map_apply]
    have hS : poissonConditioningDepSplitEquiv A B ⁻¹' (univ.pi s ×ˢ univ.pi t) = univ.pi (fun i ↦ s i ×ˢ t i) := by
      ext x
      simp [poissonConditioningDepSplitEquiv, MeasurableEquiv.coe_mk, Set.mem_pi, forall_and]
    rw [hS]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

private theorem measure_pi_smul_finite {I X : Type*} [Fintype I] [MeasurableSpace X]
    (a : I → ℝ≥0∞) (ha : ∀ i, a i ≠ ⊤) (ν : I → Measure X) [∀ i, IsFiniteMeasure (ν i)] :
    (Measure.pi fun i ↦ a i • ν i) = (∏ i, a i) • Measure.pi ν := by
  letI : ∀ i, IsFiniteMeasure (a i • ν i) := fun i ↦ by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ha i).lt_top (measure_lt_top _ _)
  letI : ∀ i, SigmaFinite (a i • ν i) := fun _ ↦ inferInstance
  apply Measure.pi_eq
  intro S _
  simp [Measure.smul_apply, Measure.pi_pi, Finset.prod_mul_distrib]

local instance poissonScheduleConditioning_unitVolume : IsProbabilityMeasure (volume : Measure UnitTorus) where
  measure_univ := by rw [torusVolume4]; norm_num

/-- Conditioning every stage on its count leaves independent arrays of
locations and marks, also for a product law of several fresh marks. -/
theorem measure_pi_unitTorusPoissonSchedule_conditioning_withMarks
    {Z : Type*} [MeasurableSpace Z] {n : ℕ} (ν : Measure Z) [IsProbabilityMeasure ν] (r : Fin n → ℝ≥0) :
    (Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν) (r i)) =
      Measure.sum fun counts : Fin n → ℕ ↦ (∏ i, poissonPMF (r i) (counts i)) •
        (((Measure.pi fun i ↦ Measure.pi fun _ : Fin (counts i) ↦ (volume : Measure UnitTorus)).prod
          (Measure.pi fun i ↦ Measure.pi fun _ : Fin (counts i) ↦ ν)).map
            (fun p ↦ unitTorusPoissonScheduleAtCountsWithMarks counts p.1 p.2)) := by
  rw [measure_pi_poissonCandidates_counted_fibers]
  congr 1
  funext k
  let Mp (i : Fin n) : Measure (Fin (k i) → UnitTorus × Z) :=
    Measure.pi (fun _ ↦ (volume : Measure UnitTorus).prod ν)
  let Mc (i : Fin n) : Measure (Fin (k i) → UnitTorus) := Measure.pi (fun _ ↦ volume)
  let Mm (i : Fin n) : Measure (Fin (k i) → Z) := Measure.pi (fun _ ↦ ν)
  let e (i : Fin n) := MeasurableEquiv.arrowProdEquivProdArrow UnitTorus Z (Fin (k i))
  have hE (i : Fin n) : MeasurePreserving (e i) (Mp i) ((Mc i).prod (Mm i)) :=
    measurePreserving_arrowProdEquivProdArrow UnitTorus Z (Fin (k i)) _ _
  letI : ∀ i, IsProbabilityMeasure (Mp i) := fun _ ↦ Measure.pi.instIsProbabilityMeasure _
  letI : ∀ i, IsFiniteMeasure (Mc i) := fun _ ↦ Measure.pi.instIsFiniteMeasure _
  letI : ∀ i, IsProbabilityMeasure (Mm i) := fun _ ↦ Measure.pi.instIsProbabilityMeasure _
  have hPair := (measurePreserving_poissonConditioningDepSplitEquiv Mc Mm).comp
    (measurePreserving_pi Mp (fun i ↦ (Mc i).prod (Mm i)) hE)
  let H (u : ∀ i, Fin (k i) → UnitTorus × Z) (i : Fin n) := candidateMk (k i) (u i)
  have hH : MeasurePreserving H (Measure.pi Mp) (Measure.pi fun i ↦ (Mp i).map (candidateMk (k i))) :=
    measurePreserving_pi Mp _ (fun i ↦ ⟨measurable_candidate_mk (k i), rfl⟩)
  have hMap := measurable_unitTorusPoissonScheduleAtCountsWithMarks (Z := Z) k
  simp only [candidateCountFibre]
  rw [measure_pi_smul_finite _ (fun i ↦ (poissonPMF (r i)).apply_ne_top (k i)), ← hH.map_eq, ← hPair.map_eq,
    Measure.map_map hMap hPair.measurable]
  rfl

/-- The original one-real-mark conditional law. -/
theorem measure_pi_unitTorusPoissonSchedule_conditioning {n : ℕ} (r : Fin n → ℝ≥0) :
    (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)) =
      Measure.sum fun counts : Fin n → ℕ ↦ (∏ i, poissonPMF (r i) (counts i)) •
        (((Measure.pi fun i ↦ Measure.pi fun _ : Fin (counts i) ↦ (volume : Measure UnitTorus)).prod
          (Measure.pi fun i ↦ Measure.pi fun _ : Fin (counts i) ↦ ActivationDecisionTree.uniformMark)).map
            (fun p ↦ unitTorusPoissonScheduleAtCounts counts p.1 p.2)) :=
  measure_pi_unitTorusPoissonSchedule_conditioning_withMarks ActivationDecisionTree.uniformMark r

theorem poissonConditioning_prod_smul_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν] {a : ℝ≥0∞} (_ha : a ≠ ⊤) :
    μ.prod (a • ν) = a • (μ.prod ν) := by
  letI : IsFiniteMeasure (a • ν) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top _ha.lt_top (measure_lt_top _ _)⟩
  ext S hS
  rw [Measure.prod_apply hS, Measure.smul_apply, Measure.prod_apply hS, smul_eq_mul]
  simp_rw [Measure.smul_apply, smul_eq_mul]
  exact lintegral_const_mul _ (measurable_measure_prodMk_left hS)

/-- Disintegrate a Bochner expectation over the counts, centres and
fresh marks, retaining arbitrary independent data as a product factor. -/
theorem integral_unitTorusPoissonSchedule_counts_centres_marks
    {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Z) [IsProbabilityMeasure ν]
    {n : ℕ} (r : Fin n → ℝ≥0)
    (F : Ω × (Fin n → CandidateConfiguration (UnitTorus × Z)) → E) (hF : Measurable F)
    (hI : Integrable F (P.prod (Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν) (r i)))) :
    (∫ p, F p ∂P.prod (Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν) (r i))) =
      ∑' k : Fin n → ℕ, (∏ i, poissonPMFReal (r i) (k i)) •
        ∫ ω, ∫ c : ∀ i, Fin (k i) → UnitTorus, ∫ u : ∀ i, Fin (k i) → Z,
          F (ω, unitTorusPoissonScheduleAtCountsWithMarks k c u)
          ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ν)
          ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i) ↦ (volume : Measure UnitTorus)) ∂P := by
  let a (k : Fin n → ℕ) : ℝ≥0∞ := ∏ i, poissonPMF (r i) (k i)
  let Mc (k : Fin n → ℕ) := Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ (volume : Measure UnitTorus)
  let Mm (k : Fin n → ℕ) := Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ν
  let A (k : Fin n → ℕ) (p : (∀ i, Fin (k i) → UnitTorus) × (∀ i, Fin (k i) → Z)) :=
    unitTorusPoissonScheduleAtCountsWithMarks k p.1 p.2
  have hA (k : Fin n → ℕ) : Measurable (A k) := measurable_unitTorusPoissonScheduleAtCountsWithMarks k
  let B (k : Fin n → ℕ) := (Mc k).prod (Mm k)
  let N (k : Fin n → ℕ) := a k • (B k).map (A k)
  have ha (k : Fin n → ℕ) : a k ≠ ⊤ := ENNReal.prod_ne_top fun i _ ↦ (poissonPMF (r i)).apply_ne_top (k i)
  letI : ∀ k, IsFiniteMeasure (Mc k) := fun _ ↦ Measure.pi.instIsFiniteMeasure _
  letI : ∀ k, IsProbabilityMeasure (Mm k) := fun _ ↦ Measure.pi.instIsProbabilityMeasure _
  letI : ∀ k, IsFiniteMeasure (B k) := fun k ↦ inferInstanceAs (IsFiniteMeasure ((Mc k).prod (Mm k)))
  letI : ∀ k, IsFiniteMeasure ((B k).map (A k)) := fun _ ↦ inferInstance
  letI : ∀ k, IsFiniteMeasure (N k) := fun k ↦ ⟨by
    rw [show N k = a k • (B k).map (A k) from rfl, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ha k).lt_top (measure_lt_top _ _)⟩
  letI : ∀ k, SFinite (N k) := fun _ ↦ inferInstance
  have hP : P.prod (Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν) (r i)) =
      Measure.sum (fun k ↦ P.prod (N k)) := by
    rw [measure_pi_unitTorusPoissonSchedule_conditioning_withMarks]
    exact Measure.prod_sum_right P N
  rw [hP, integral_sum_measure (hP ▸ hI)]
  apply tsum_congr
  intro k
  have haR : (a k).toReal = ∏ i, poissonPMFReal (r i) (k i) := by
    change (∏ i, poissonPMF (r i) (k i)).toReal = _
    rw [ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact ENNReal.toReal_ofReal poissonPMFReal_nonneg
  have hPk : P.prod (N k) = a k • (P.prod (B k)).map (Prod.map id (A k)) := by
    change P.prod (a k • (B k).map (A k)) = _
    rw [poissonConditioning_prod_smul_right _ _ (ha k), ← Measure.map_prod_map _ _ measurable_id (hA k), Measure.map_id]
  rw [hPk, integral_smul_measure]
  change ((a k).toReal) • (∫ x, F x ∂(P.prod (B k)).map (Prod.map id (A k))) =
    (∏ i, poissonPMFReal (r i) (k i)) • _
  rw [← haR]
  by_cases h0 : a k = 0
  · simp [← haR, h0]
  have hTerm : Integrable F (P.prod (N k)) := hI.mono_measure (hP.symm ▸ Measure.le_sum _ k)
  rw [hPk] at hTerm
  have hMap := (integrable_smul_measure h0 (ha k)).mp hTerm
  have hMeas := (measurable_id : Measurable (id : Ω → Ω)).prodMap (hA k)
  have hInt := (integrable_map_measure hF.aestronglyMeasurable hMeas.aemeasurable).mp hMap
  rw [integral_map hMeas.aemeasurable hF.aestronglyMeasurable]
  congr 1
  let G (p : Ω × ((∀ i, Fin (k i) → UnitTorus) × (∀ i, Fin (k i) → Z))) := F (p.1, A k p.2)
  change (∫ p, G p ∂P.prod (B k)) = _
  rw [integral_prod G hInt]
  apply integral_congr_ae
  filter_upwards [hInt.prod_right_ae] with ω hSlice
  exact integral_prod _ hSlice

/-- Real expectations for the original one-mark physical experiment. -/
theorem integral_physicalScreeningProductLaw_counts_centres_marks {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (F : Ω × (Fin n → UnitTorusCandidate) → ℝ) (hF : Measurable F)
    (hI : Integrable F (physicalScreeningProductLaw P L q)) :
    (∫ p, F p ∂physicalScreeningProductLaw P L q) =
      ∑' k : Fin n → ℕ, (∏ i, poissonPMFReal ((q i).poissonRate L) (k i)) *
        ∫ ω, ∫ c : ∀ i, Fin (k i) → UnitTorus, ∫ u : ∀ i, Fin (k i) → ℝ,
          F (ω, unitTorusPoissonScheduleAtCounts k c u)
          ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark)
          ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i) ↦ (volume : Measure UnitTorus)) ∂P := by
  simpa only [smul_eq_mul,physicalScreeningProductLaw,unitTorusMarkedCentreLaw,
    unitTorusPoissonScheduleAtCounts] using integral_unitTorusPoissonSchedule_counts_centres_marks P
      ActivationDecisionTree.uniformMark (fun i ↦ (q i).poissonRate L) F hF hI

theorem integrable_physicalScreeningProductLaw_at_counts {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (F : Ω × (Fin n → UnitTorusCandidate) → ℝ) (hF : Measurable F)
    (hI : Integrable F (physicalScreeningProductLaw P L q))
    (k : Fin n → ℕ) (hk : (∏ i, poissonPMF ((q i).poissonRate L) (k i)) ≠ 0) :
    Integrable (fun p ↦ F (p.1, unitTorusPoissonScheduleAtCounts k p.2.1 p.2.2))
      (P.prod ((Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ (volume : Measure UnitTorus)).prod
          (Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark))) := by
  let r (i : Fin n) := (q i).poissonRate L
  let a (j : Fin n → ℕ) : ℝ≥0∞ := ∏ i, poissonPMF (r i) (j i)
  let B (j : Fin n → ℕ) := (Measure.pi fun i ↦ Measure.pi fun _ : Fin (j i) ↦ (volume : Measure UnitTorus)).prod
    (Measure.pi fun i ↦ Measure.pi fun _ : Fin (j i) ↦ ActivationDecisionTree.uniformMark)
  let A (j : Fin n → ℕ) (p : (∀ i, Fin (j i) → UnitTorus) × (∀ i, Fin (j i) → ℝ)) :=
    unitTorusPoissonScheduleAtCounts j p.1 p.2
  have hA (j : Fin n → ℕ) : Measurable (A j) := measurable_unitTorusPoissonScheduleAtCounts j
  let N (j : Fin n → ℕ) := a j • (B j).map (A j)
  have ha (j : Fin n → ℕ) : a j ≠ ⊤ := ENNReal.prod_ne_top fun i _ ↦ (poissonPMF (r i)).apply_ne_top (j i)
  letI : ∀ j, IsFiniteMeasure (B j) := fun j ↦ by
    let Mc := Measure.pi fun i ↦ Measure.pi fun _ : Fin (j i) ↦ (volume : Measure UnitTorus)
    let Mm := Measure.pi fun i ↦ Measure.pi fun _ : Fin (j i) ↦ ActivationDecisionTree.uniformMark
    letI : IsFiniteMeasure Mc := Measure.pi.instIsFiniteMeasure _
    letI : IsProbabilityMeasure Mm := Measure.pi.instIsProbabilityMeasure _
    change IsFiniteMeasure (Mc.prod Mm)
    infer_instance
  letI : ∀ j, IsFiniteMeasure ((B j).map (A j)) := fun _ ↦ inferInstance
  letI : ∀ j, IsFiniteMeasure (N j) := fun j ↦ ⟨by
    rw [show N j = a j • (B j).map (A j) from rfl, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ha j).lt_top (measure_lt_top _ _)⟩
  letI : ∀ j, SFinite (N j) := fun _ ↦ inferInstance
  have hP : physicalScreeningProductLaw P L q = Measure.sum (fun j ↦ P.prod (N j)) := by
    change P.prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)) = _
    rw [measure_pi_unitTorusPoissonSchedule_conditioning]
    exact Measure.prod_sum_right P N
  have hPk : P.prod (N k) = a k • (P.prod (B k)).map (Prod.map id (A k)) := by
    change P.prod (a k • (B k).map (A k)) = _
    rw [poissonConditioning_prod_smul_right _ _ (ha k), ← Measure.map_prod_map _ _ measurable_id (hA k), Measure.map_id]
  have hTerm : Integrable F (P.prod (N k)) := hI.mono_measure (hP.symm ▸ Measure.le_sum _ k)
  rw [hPk] at hTerm
  have hMap := (integrable_smul_measure hk (ha k)).mp hTerm
  have hMeas := (measurable_id : Measurable (id : Ω → Ω)).prodMap (hA k)
  exact (integrable_map_measure hF.aestronglyMeasurable hMeas.aemeasurable).mp hMap

theorem poissonConditioning_measurePreserving_product_maps {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    {P : Measure X} {Q : Measure Y} {P' : Measure X'} {Q' : Measure Y'}
    [SFinite P] [SFinite Q] {f : X → X'} {g : Y → Y'}
    (hf : MeasurePreserving f P P') (hg : MeasurePreserving g Q Q') :
    MeasurePreserving (Prod.map f g) (P.prod Q) (P'.prod Q') := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]

theorem poissonConditioning_measurePreserving_swap_middle {X Y C M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace C] [MeasurableSpace M] (P : Measure X) (Q : Measure Y) (R : Measure C) (S : Measure M)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] [IsFiniteMeasure S] :
    MeasurePreserving (fun p : (X × C) × (Y × M) ↦ ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((P.prod R).prod (Q.prod S)) ((P.prod Q).prod (R.prod S)) := by
  have h₁ := measurePreserving_prodAssoc P R (Q.prod S)
  have h₂ := poissonConditioning_measurePreserving_product_maps (MeasurePreserving.id P)
    ((measurePreserving_prodAssoc R Q S).symm _)
  have h₃ := poissonConditioning_measurePreserving_product_maps (MeasurePreserving.id P)
    (poissonConditioning_measurePreserving_product_maps (Measure.measurePreserving_swap (μ := R) (ν := Q)) (MeasurePreserving.id S))
  have h₄ := poissonConditioning_measurePreserving_product_maps (MeasurePreserving.id P) (measurePreserving_prodAssoc Q R S)
  have h₅ := (measurePreserving_prodAssoc P Q (R.prod S)).symm _
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

theorem ae_integrable_physicalScreeningProductLaw_fixed_centres {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (F : (X × Y) × (Fin n → UnitTorusCandidate) → ℝ) (hF : Measurable F)
    (hI : Integrable F (physicalScreeningProductLaw (P.prod Q) L q))
    (k : Fin n → ℕ) (hk : (∏ i, poissonPMF ((q i).poissonRate L) (k i)) ≠ 0) :
    let Mc := Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ (volume : Measure UnitTorus)
    let Mm := Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark
    ∀ᵐ x ∂P, ∀ᵐ c ∂Mc, Integrable (fun p ↦ F ((x,p.1),unitTorusPoissonScheduleAtCounts k c p.2)) (Q.prod Mm) := by
  intro Mc Mm
  let C := (i : Fin n) → Fin (k i) → UnitTorus
  let M := (i : Fin n) → Fin (k i) → ℝ
  let G (p : ((X × Y) × (C × M))) := F (p.1, unitTorusPoissonScheduleAtCounts k p.2.1 p.2.2)
  have hGM : Measurable G := hF.comp (measurable_id.prodMap (measurable_unitTorusPoissonScheduleAtCounts k))
  have hGI : Integrable G ((P.prod Q).prod (Mc.prod Mm)) :=
    integrable_physicalScreeningProductLaw_at_counts (P.prod Q) L q F hF hI k hk
  letI : IsFiniteMeasure Mc := Measure.pi.instIsFiniteMeasure _
  letI : IsProbabilityMeasure Mm := Measure.pi.instIsProbabilityMeasure _
  have hSwap := poissonConditioning_measurePreserving_swap_middle P Q Mc Mm
  have hI' := (hSwap.integrable_comp hGM.aestronglyMeasurable).mpr hGI
  exact Measure.ae_ae_of_ae_prod hI'.prod_right_ae

/-- Positivity of the conditional expectations in the fixed-centre
experiment implies positivity of the original expectation. The second
independent noise coordinate can be integrated after fixing the centres. -/
theorem integral_nonneg_of_poissonSchedule_fixed_centres {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (F : (X × Y) × (Fin n → UnitTorusCandidate) → ℝ) (hF : Measurable F)
    (hI : Integrable F (physicalScreeningProductLaw (P.prod Q) L q))
    (hC : ∀ (k : Fin n → ℕ), (∏ i, poissonPMF ((q i).poissonRate L) (k i)) ≠ 0 →
      ∀ᵐ x ∂P, ∀ᵐ c ∂(Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ (volume : Measure UnitTorus)),
        0 ≤ ∫ y, ∫ u : ∀ i, Fin (k i) → ℝ,
          F ((x,y), unitTorusPoissonScheduleAtCounts k c u)
          ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark) ∂Q) :
    0 ≤ ∫ p, F p ∂physicalScreeningProductLaw (P.prod Q) L q := by
  rw [integral_physicalScreeningProductLaw_counts_centres_marks (P.prod Q) L q F hF hI]
  apply tsum_nonneg
  intro k
  let a : ℝ≥0∞ := ∏ i, poissonPMF ((q i).poissonRate L) (k i)
  let aR : ℝ := ∏ i, poissonPMFReal ((q i).poissonRate L) (k i)
  have haR : a.toReal = aR := by
    unfold a aR
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal poissonPMFReal_nonneg
  change 0 ≤ aR * _
  by_cases hk : a = 0
  · rw [← haR, hk, ENNReal.toReal_zero, zero_mul]
  let C := (i : Fin n) → Fin (k i) → UnitTorus
  let M := (i : Fin n) → Fin (k i) → ℝ
  let Mc : Measure C := Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ (volume : Measure UnitTorus)
  let Mm : Measure M := Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark
  let G (p : ((X × Y) × (C × M))) := F (p.1, unitTorusPoissonScheduleAtCounts k p.2.1 p.2.2)
  have hGM : Measurable G := hF.comp (measurable_id.prodMap (measurable_unitTorusPoissonScheduleAtCounts k))
  have hGI : Integrable G ((P.prod Q).prod (Mc.prod Mm)) :=
    integrable_physicalScreeningProductLaw_at_counts (P.prod Q) L q F hF hI k hk
  let H (p : (X × Y) × C) := ∫ u, F (p.1, unitTorusPoissonScheduleAtCounts k p.2 u) ∂Mm
  have hHI : Integrable H ((P.prod Q).prod Mc) :=
    (((measurePreserving_prodAssoc (P.prod Q) Mc Mm).integrable_comp hGM.aestronglyMeasurable).mpr hGI).integral_prod_left
  have hHM : AEStronglyMeasurable H ((P.prod Q).prod Mc) := hHI.aestronglyMeasurable
  let e' : ((X × Y) × C) ≃ᵐ (X × (Y × C)) := MeasurableEquiv.prodAssoc
  have hHI' : Integrable (H ∘ e'.symm) (P.prod (Q.prod Mc)) :=
    (((measurePreserving_prodAssoc P Q Mc).symm e').integrable_comp hHM).mpr hHI
  change 0 ≤ aR * ∫ p, ∫ c, H (p,c) ∂Mc ∂P.prod Q
  apply mul_nonneg (Finset.prod_nonneg fun _ _ ↦ poissonPMFReal_nonneg)
  rw [← integral_prod H hHI, ← ((measurePreserving_prodAssoc P Q Mc).symm e').integral_comp e'.symm.measurableEmbedding H]
  change 0 ≤ ∫ z, (H ∘ e'.symm) z ∂P.prod (Q.prod Mc)
  rw [integral_prod _ hHI']
  apply integral_nonneg_of_ae
  filter_upwards [hHI'.prod_right_ae, hC k hk] with x hx hcx
  rw [integral_prod_symm _ hx]
  exact integral_nonneg_of_ae hcx

theorem ae_of_poissonSchedule_fixed_centres {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (S : Set (Ω × (Fin n → UnitTorusCandidate))) (hS : MeasurableSet S)
    (hC : ∀ (k : Fin n → ℕ) (ω : Ω) (c : ∀ i, Fin (k i) → UnitTorus),
      ∀ᵐ u ∂(Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark),
        (ω,unitTorusPoissonScheduleAtCounts k c u) ∈ S) :
    ∀ᵐ p ∂physicalScreeningProductLaw P L q, p ∈ S := by
  let ν := physicalScreeningProductLaw P L q
  letI : IsProbabilityMeasure ν := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let F : Ω × (Fin n → UnitTorusCandidate) → ℝ := Sᶜ.indicator 1
  have hFM : Measurable F := measurable_const.indicator hS.compl
  have hFI : Integrable F ν := (integrable_const 1).indicator hS.compl
  have hZ : (∫ p, F p ∂ν) = 0 := by
    rw [show ν = physicalScreeningProductLaw P L q from rfl, integral_physicalScreeningProductLaw_counts_centres_marks P L q F hFM hFI]
    have hInner (k : Fin n → ℕ) (ω : Ω) (c : ∀ i, Fin (k i) → UnitTorus) :
        (∫ u, F (ω,unitTorusPoissonScheduleAtCounts k c u)
          ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark)) = 0 := by
      calc
        _ = ∫ _ : ∀ i, Fin (k i) → ℝ, (0 : ℝ)
            ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark) := by
          apply integral_congr_ae
          filter_upwards [hC k ω c] with u hu
          exact indicator_of_not_mem (show (ω,unitTorusPoissonScheduleAtCounts k c u) ∉ Sᶜ by simpa using hu) _
        _ = _ := integral_zero _ _
    simp_rw [hInner, integral_zero, mul_zero, tsum_zero]
  have hM : ν.real Sᶜ = 0 := (integral_indicator_one hS.compl).symm.trans hZ
  apply ae_iff.mpr
  exact ((ENNReal.toReal_eq_zero_iff _).mp hM).resolve_right (measure_ne_top ν _)

end
end FixedMass
