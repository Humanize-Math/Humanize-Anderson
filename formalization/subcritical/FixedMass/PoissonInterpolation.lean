import FixedMass.PoissonCandidates
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Differentiation of the finite-volume Poisson series in v9, §10.2. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def expTerm (a : ℕ → E) (n : ℕ) (r : ℝ) : E :=
  (r ^ n / n.factorial) • a n

private theorem summable_expTerm (a : ℕ → E) {B : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ B) (r : ℝ) : Summable (fun n ↦ expTerm a n r) := by
  refine Summable.of_norm_bounded _ ((Real.summable_pow_div_factorial |r|).mul_right B) ?_
  intro n
  simp only [expTerm, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_nonneg (show (0 : ℝ) ≤ n.factorial by positivity)]
  exact mul_le_mul_of_nonneg_left (ha n) (by positivity)

omit [CompleteSpace E] in
private theorem hasDerivAt_expTerm (a : ℕ → E) (n : ℕ) (r : ℝ) :
    HasDerivAt (expTerm a n)
      (match n with
        | 0 => 0
        | k + 1 => (r ^ k / k.factorial) • a (k + 1)) r := by
  cases n with
  | zero =>
    rw [show expTerm a 0 = fun _ ↦ a 0 by funext x; simp [expTerm]]
    exact hasDerivAt_const r (a 0)
  | succ k =>
    have h := ((((hasDerivAt_id r).pow (k + 1)).div_const (↑(k + 1).factorial : ℝ)).smul_const
      (a (k + 1)))
    convert h using 2
    simp [expTerm, id]
    rw [show k + 1 = k.succ by rfl, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private theorem hasDerivAt_expSeries (a : ℕ → E) {B : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ B) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑' n, expTerm a n s)
      (∑' n, expTerm (fun k ↦ a (k + 1)) n r) r := by
  let D : ℕ → ℝ → E := fun n s ↦ match n with
    | 0 => 0
    | k + 1 => expTerm (fun j ↦ a (j + 1)) k s
  let C := |r| + 1
  let bound : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => C ^ k / k.factorial * B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : Summable bound := by
    apply (summable_nat_add_iff 1).mp
    exact (Real.summable_pow_div_factorial C).mul_right B
  have hr : r ∈ Ioo (r - 1) (r + 1) := ⟨by linarith, by linarith⟩
  have hDer := hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo
    (convex_Ioo (r - 1) (r + 1)).isPreconnected
    (fun n s _ ↦ hasDerivAt_expTerm a n s)
    (g' := D) (y₀ := r) ?_ hr (summable_expTerm a ha r) hr
  · have hSum : Summable (fun n ↦ D n r) :=
      (summable_nat_add_iff 1).mp (summable_expTerm _ (fun n ↦ ha (n + 1)) r)
    rw [hSum.tsum_eq_zero_add, show D 0 r = 0 by rfl, zero_add] at hDer
    exact hDer
  · intro n s hs
    have hsC : |s| ≤ C := by
      apply abs_le.mpr
      have hr₁ := neg_abs_le r
      have hr₂ := le_abs_self r
      exact ⟨by dsimp [C]; linarith [hs.1], by dsimp [C]; linarith [hs.2]⟩
    cases n with
    | zero => simp [D, bound]
    | succ k =>
      change ‖expTerm (fun j ↦ a (j + 1)) k s‖ ≤ C ^ k / k.factorial * B
      simp only [expTerm, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_nonneg (show (0 : ℝ) ≤ k.factorial by positivity)]
      exact mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hsC _) (by positivity))
        (ha _) (norm_nonneg _) (by positivity)

/-- Real-analytic extension of the expectation with a Poisson count,
defined also at negative values of the parameter for differentiation. -/
def poissonSeries (a : ℕ → E) (r : ℝ) : E :=
  Real.exp (-r) • (∑' n, expTerm a n r)

theorem poissonSeries_zero (a : ℕ → E) : poissonSeries a 0 = a 0 := by
  rw [poissonSeries,neg_zero,Real.exp_zero,one_smul,tsum_eq_single 0]
  · simp [expTerm]
  · intro j hj
    simp [expTerm,zero_pow hj]

theorem poissonSeries_sub (a b : ℕ → E) {B : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ B) (hb : ∀ n, ‖b n‖ ≤ B) (r : ℝ) :
    poissonSeries (fun n ↦ a n - b n) r = poissonSeries a r - poissonSeries b r := by
  unfold poissonSeries
  have h : (fun n ↦ expTerm (fun n ↦ a n - b n) n r) =
      fun n ↦ expTerm a n r - expTerm b n r := by
    funext n
    simp only [expTerm, smul_sub]
  rw [h]
  rw [(summable_expTerm a ha r).tsum_sub (summable_expTerm b hb r), smul_sub]

/-- Differentiating the expected statistic inserts one extra point
in the count series and subtracts the original statistic. -/
theorem hasDerivAt_poissonSeries (a : ℕ → E) {B : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ B) (r : ℝ) :
    HasDerivAt (poissonSeries a) (poissonSeries (fun n ↦ a (n + 1) - a n) r) r := by
  rw [poissonSeries_sub _ _ (fun n ↦ ha _) ha]
  have h := ((hasDerivAt_id r).neg.exp).smul (hasDerivAt_expSeries a ha r)
  simpa [poissonSeries, neg_smul, id, sub_eq_add_neg, add_comm] using h

theorem poissonSeries_nonneg_rate (a : ℕ → E) {B : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ B) (r : ℝ≥0) :
    poissonSeries a r = ∑' n, poissonPMFReal r n • a n := by
  unfold poissonSeries
  rw [← (summable_expTerm _ ha _).tsum_const_smul]
  apply tsum_congr
  intro n
  rw [expTerm, poissonPMFReal, smul_smul, mul_div_assoc]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private def conditionalStatistic (F : CandidateConfiguration X → E) (n : ℕ) : E :=
  ∫ u, F (candidateMk n u) ∂Measure.pi (fun _ : Fin n ↦ μ)

omit [CompleteSpace E] in
private theorem norm_conditionalStatistic_le (F : CandidateConfiguration X → E)
    {B : ℝ} (hB : ∀ w, ‖F w‖ ≤ B) (n : ℕ) :
    ‖conditionalStatistic μ F n‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const
    (μ := Measure.pi (fun _ : Fin n ↦ μ)) (Filter.Eventually.of_forall fun u ↦ hB (candidateMk n u))
  simpa [conditionalStatistic, Measure.real_def] using h

theorem integral_poissonCandidates (F : CandidateConfiguration X → E)
    (hF : StronglyMeasurable F) {B : ℝ} (hB : ∀ w, ‖F w‖ ≤ B) (r : ℝ≥0) :
    (∫ w, F w ∂poissonCandidates μ r) = poissonSeries (conditionalStatistic μ F) r := by
  have hI : Integrable F (poissonCandidates μ r) :=
    ⟨hF.aestronglyMeasurable, hasFiniteIntegral_of_bounded (Filter.Eventually.of_forall hB)⟩
  rw [poissonCandidates, integral_sum_measure hI,
    poissonSeries_nonneg_rate _ (norm_conditionalStatistic_le μ F hB)]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, integral_map (measurable_candidate_mk n).aemeasurable
      hF.aestronglyMeasurable]
  change (ENNReal.ofReal (poissonPMFReal r n)).toReal • conditionalStatistic μ F n = _
  rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg]

private def countInsert (n : ℕ) : X × (Fin n → X) ≃ᵐ (Fin (n + 1) → X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ ↦ X) (0 : Fin (n + 1))).symm

def insertCandidate (x : X) (w : CandidateConfiguration X) : CandidateConfiguration X :=
  candidateMk (w.1 + 1) (countInsert w.1 (x, w.2))

private theorem countInsert_preserves (n : ℕ) :
    MeasurePreserving (countInsert (X := X) n) (μ.prod (Measure.pi (fun _ : Fin n ↦ μ)))
      (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (0 : Fin (n + 1))).symm _

private theorem conditionalStatistic_insert (F : CandidateConfiguration X → E)
    (hF : StronglyMeasurable F) {B : ℝ} (hB : ∀ w, ‖F w‖ ≤ B) (n : ℕ) :
    conditionalStatistic μ F (n + 1) - conditionalStatistic μ F n =
      ∫ x, ∫ u, (F (insertCandidate x (candidateMk n u)) - F (candidateMk n u))
        ∂Measure.pi (fun _ : Fin n ↦ μ) ∂μ := by
  let μn := Measure.pi (fun _ : Fin n ↦ μ)
  let A : X × (Fin n → X) → E := fun xu ↦ F (insertCandidate xu.1 (candidateMk n xu.2))
  let D : X × (Fin n → X) → E := fun xu ↦ F (candidateMk n xu.2)
  have hA : StronglyMeasurable A :=
    hF.comp_measurable ((measurable_candidate_mk _).comp (countInsert n).measurable)
  have hD : StronglyMeasurable D :=
    hF.comp_measurable ((measurable_candidate_mk _).comp measurable_snd)
  have hIntA : Integrable A (μ.prod μn) :=
    ⟨hA.aestronglyMeasurable, hasFiniteIntegral_of_bounded (Filter.Eventually.of_forall fun _ ↦ hB _)⟩
  have hIntD : Integrable D (μ.prod μn) :=
    ⟨hD.aestronglyMeasurable, hasFiniteIntegral_of_bounded (Filter.Eventually.of_forall fun _ ↦ hB _)⟩
  have hOne : (∫ xu, A xu ∂μ.prod μn) = conditionalStatistic μ F (n + 1) := by
    change (∫ xu, F (candidateMk (n + 1) (countInsert n xu)) ∂μ.prod μn) = _
    unfold conditionalStatistic
    rw [← (countInsert_preserves μ n).map_eq]
    exact (integral_map (μ := μ.prod μn) (countInsert n).measurable.aemeasurable
      (hF.comp_measurable (measurable_candidate_mk _)).aestronglyMeasurable).symm
  have hTwo : (∫ xu, D xu ∂μ.prod μn) = conditionalStatistic μ F n := by
    rw [integral_prod D hIntD]
    change (∫ _ : X, conditionalStatistic μ F n ∂μ) = _
    simp
  rw [← hOne, ← hTwo, ← integral_sub hIntA hIntD,
    integral_prod (fun xu ↦ A xu - D xu) (hIntA.sub hIntD)]

/-- Poisson insertion formula with actual iid points at fixed count.
The same identity applies with a product law for locations and marks. -/
theorem hasDerivAt_poissonCandidates_insert (F : CandidateConfiguration X → E)
    (hF : StronglyMeasurable F) {B : ℝ} (hB : ∀ w, ‖F w‖ ≤ B) (r : ℝ≥0) :
    HasDerivAt (poissonSeries (conditionalStatistic μ F))
      (∑' n, poissonPMFReal r n •
        ∫ x, ∫ u, (F (insertCandidate x (candidateMk n u)) - F (candidateMk n u))
          ∂Measure.pi (fun _ : Fin n ↦ μ) ∂μ) (r : ℝ) := by
  have ha := norm_conditionalStatistic_le μ F hB
  have hc : ∀ n, ‖conditionalStatistic μ F (n + 1) - conditionalStatistic μ F n‖ ≤ B + B :=
    fun n ↦ (norm_sub_le _ _).trans (add_le_add (ha _) (ha _))
  have h := hasDerivAt_poissonSeries (conditionalStatistic μ F) ha (r : ℝ)
  rw [poissonSeries_nonneg_rate _ hc] at h
  simpa only [conditionalStatistic_insert μ F hF hB] using h

theorem measurable_insertCandidate_fixed (x : X) :
    Measurable (insertCandidate x) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact ((measurable_candidate_mk _).comp
    ((countInsert n).measurable.comp (measurable_const.prodMk measurable_id))) hS

/-- In the actual Poisson law the derivative is the averaged add-one
cost, with the new marked point integrated against its location law. -/
theorem hasDerivAt_poissonCandidates_integrated_insert (F : CandidateConfiguration X → E)
    (hF : StronglyMeasurable F) {B : ℝ} (hB : ∀ w, ‖F w‖ ≤ B) (r : ℝ≥0) :
    HasDerivAt (poissonSeries (conditionalStatistic μ F))
      (∫ x, ∫ w, F (insertCandidate x w) - F w ∂poissonCandidates μ r ∂μ) (r : ℝ) := by
  let D (x : X) (w : CandidateConfiguration X) := F (insertCandidate x w) - F w
  have hD (x : X) : StronglyMeasurable (D x) :=
    (hF.comp_measurable (measurable_insertCandidate_fixed x)).sub hF
  have hDB (x : X) (w : CandidateConfiguration X) : ‖D x w‖ ≤ B + B :=
    (norm_sub_le _ _).trans (add_le_add (hB _) (hB _))
  let N (n : ℕ) (x : X) := ∫ u, D x (candidateMk n u) ∂Measure.pi (fun _ : Fin n ↦ μ)
  have hN (n : ℕ) : StronglyMeasurable (N n) := by
    have hJoint : StronglyMeasurable (fun z : X × (Fin n → X) ↦ D z.1 (candidateMk n z.2)) :=
      (hF.comp_measurable ((measurable_candidate_mk (n + 1)).comp (countInsert n).measurable)).sub
        (hF.comp_measurable ((measurable_candidate_mk n).comp measurable_snd))
    exact hJoint.integral_prod_right'
  have hNB (n : ℕ) (x : X) : ‖N n x‖ ≤ B + B :=
    norm_conditionalStatistic_le μ (D x) (hDB x) n
  have hEq (x : X) : (∫ w, D x w ∂poissonCandidates μ r) =
      ∑' n, poissonPMFReal r n • N n x := by
    rw [integral_poissonCandidates μ (D x) (hD x) (hDB x)]
    exact poissonSeries_nonneg_rate (fun n ↦ N n x) (fun n ↦ hNB n x) r
  have hBound : Summable (fun n ↦ poissonPMFReal r n * (B + B)) :=
    (poissonPMFRealSum r).summable.mul_right _
  have hPoint (x : X) : Summable (fun n ↦ poissonPMFReal r n • N n x) := by
    apply Summable.of_norm_bounded _ hBound
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg poissonPMFReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hNB n x) poissonPMFReal_nonneg
  have hSum := hasSum_integral_of_dominated_convergence (μ := μ)
    (fun n (_ : X) ↦ poissonPMFReal r n * (B + B))
    (F := fun n x ↦ poissonPMFReal r n • N n x)
    (fun n ↦ ((hN n).const_smul _).aestronglyMeasurable)
    (fun n ↦ by
      filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg poissonPMFReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hNB n x) poissonPMFReal_nonneg)
    (Filter.Eventually.of_forall fun _ ↦ hBound)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x ↦ (hPoint x).hasSum)
  have hIntegrated := hSum.tsum_eq
  have hEach (n : ℕ) : (∫ x, poissonPMFReal r n • N n x ∂μ) =
      poissonPMFReal r n • ∫ x, N n x ∂μ :=
    integral_smul _ _
  simp_rw [hEach] at hIntegrated
  have h := hasDerivAt_poissonCandidates_insert μ F hF hB r
  change HasDerivAt (poissonSeries (conditionalStatistic μ F))
    (∑' n, poissonPMFReal r n • ∫ x, N n x ∂μ) (r : ℝ) at h
  rw [hIntegrated] at h
  change HasDerivAt (poissonSeries (conditionalStatistic μ F))
    (∫ x, ∫ w, D x w ∂poissonCandidates μ r ∂μ) (r : ℝ)
  simpa only [hEq] using h

/-- A uniform add-one estimate integrates over the whole Poisson
interpolation interval. -/
theorem norm_integral_poissonCandidates_sub_le_of_insert_bound
    (F : CandidateConfiguration X → E) (hF : StronglyMeasurable F) {B M : ℝ}
    (hB : ∀ w, ‖F w‖ ≤ B) {r s : ℝ≥0} (hrs : r ≤ s)
    (hD : ∀ t : ℝ≥0, r ≤ t → t < s →
      ‖∫ x, ∫ w, F (insertCandidate x w) - F w ∂poissonCandidates μ t ∂μ‖ ≤ M) :
    ‖(∫ w, F w ∂poissonCandidates μ s) - (∫ w, F w ∂poissonCandidates μ r)‖ ≤
      M * ((s : ℝ) - (r : ℝ)) := by
  let G := poissonSeries (conditionalStatistic μ F)
  let H (t : ℝ) :=
    ∫ x, ∫ w, F (insertCandidate x w) - F w ∂poissonCandidates μ t.toNNReal ∂μ
  have hDeriv (t : ℝ) (ht : t ∈ Icc (r : ℝ) (s : ℝ)) :
      HasDerivWithinAt G (H t) (Icc (r : ℝ) (s : ℝ)) t := by
    have ht₀ := r.coe_nonneg.trans ht.1
    have h := hasDerivAt_poissonCandidates_integrated_insert μ F hF hB t.toNNReal
    simpa only [G, H, Real.coe_toNNReal t ht₀] using h.hasDerivWithinAt
  have hBound (t : ℝ) (ht : t ∈ Ico (r : ℝ) (s : ℝ)) : ‖H t‖ ≤ M := by
    have ht₀ := r.coe_nonneg.trans ht.1
    exact hD t.toNNReal (by exact_mod_cast (show (r : ℝ) ≤ t.toNNReal by
      rw [Real.coe_toNNReal t ht₀]; exact ht.1)) (by exact_mod_cast (show (t.toNNReal : ℝ) < s by
      rw [Real.coe_toNNReal t ht₀]; exact ht.2))
  rw [integral_poissonCandidates μ F hF hB s, integral_poissonCandidates μ F hF hB r]
  exact norm_image_sub_le_of_norm_deriv_le_segment' hDeriv hBound (s : ℝ)
    (right_mem_Icc.mpr hrs)

end FixedMass
