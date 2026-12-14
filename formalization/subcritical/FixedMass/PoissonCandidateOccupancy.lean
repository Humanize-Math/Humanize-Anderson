import FixedMass.PoissonCandidates
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Moments.Basic

/-! Exponential occupancy of Poisson candidates in a measurable
spatial cube for v9, §10.3. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem measurable_finiteProduct (f : X → ℝ≥0∞) (hf : Measurable f) (n : ℕ) :
    Measurable (fun u : Fin n → X ↦ ∏ i, f (u i)) := by
  fun_prop

private theorem lintegral_finiteProduct (f : X → ℝ≥0∞) (hf : Measurable f) (n : ℕ) :
    (∫⁻ u : Fin n → X, ∏ i, f (u i) ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      (∫⁻ x, f x ∂μ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (X × (Fin n → X)) ≃ᵐ (Fin (n + 1) → X) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ X) (0 : Fin (n + 1))).symm
    have hPres : MeasurePreserving e (μ.prod (Measure.pi (fun _ : Fin n ↦ μ)))
        (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (0 : Fin (n + 1))).symm _
    have hProduct (z : X × (Fin n → X)) :
        (∏ i, f (e z i)) = f z.1 * ∏ j, f (z.2 j) := by
      have he : e z = Fin.cons z.1 z.2 := by
        change @Fin.insertNth n (fun _ ↦ X) (0 : Fin (n + 1)) z.1 z.2 = _
        exact Fin.insertNth_zero' z.1 z.2
      rw [he, Fin.prod_univ_succ]
      simp
    rw [← hPres.map_eq, lintegral_map (measurable_finiteProduct f hf _) e.measurable]
    simp only [hProduct]
    rw [lintegral_prod_mul hf.aemeasurable (measurable_finiteProduct f hf _).aemeasurable, ih,
      pow_succ']

private theorem poisson_product_series (r : ℝ≥0) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    (∑' n : ℕ, poissonPMF r n * q ^ n) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (q.toReal - 1))) := by
  let a := (r : ℝ) * q.toReal
  have hExp : HasSum (fun n : ℕ ↦ a ^ n / n.factorial) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ a
  have hEq (n : ℕ) : poissonPMFReal r n * q.toReal ^ n =
      Real.exp (-(r : ℝ)) * (a ^ n / n.factorial) := by
    rw [poissonPMFReal, show a = (r : ℝ) * q.toReal from rfl, mul_pow]
    ring
  have hSum : HasSum (fun n : ℕ ↦ poissonPMFReal r n * q.toReal ^ n)
      (Real.exp ((r : ℝ) * (q.toReal - 1))) := by
    convert hExp.mul_left (Real.exp (-(r : ℝ))) using 1
    · exact funext hEq
    · rw [← Real.exp_add]
      congr 1
      dsimp [a]
      ring
  have hTerm (n : ℕ) : poissonPMF r n * q ^ n =
      ENNReal.ofReal (poissonPMFReal r n * q.toReal ^ n) := by
    rw [ENNReal.ofReal_mul poissonPMFReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hq]
    rfl
  simp_rw [hTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg poissonPMFReal_nonneg (pow_nonneg ENNReal.toReal_nonneg n))
    hSum.summable, hSum.tsum_eq]

/-- Poisson product functional for a nonnegative measurable mark
with finite integral. -/
theorem lintegral_poissonCandidates_product (r : ℝ≥0) (f : X → ℝ≥0∞) (hf : Measurable f)
    (hfin : (∫⁻ x, f x ∂μ) ≠ ∞) :
    (∫⁻ w, ∏ i : Fin w.1, f (w.2 i) ∂poissonCandidates μ r) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * ((∫⁻ x, f x ∂μ).toReal - 1))) := by
  let F : CandidateConfiguration X → ℝ≥0∞ := fun w ↦ ∏ i : Fin w.1, f (w.2 i)
  have hF : Measurable F := by
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact measurable_finiteProduct f hf n hS
  change (∫⁻ w, F w ∂poissonCandidates μ r) = _
  rw [poissonCandidates, lintegral_sum_measure, ← poisson_product_series _ _ hfin]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, lintegral_map hF (measurable_candidate_mk n)]
  exact congrArg (poissonPMF r n * ·) (lintegral_finiteProduct μ f hf n)

/-- Number of candidates in one measurable cube, stored as a real
to use an exponential moment. -/
def candidateOccupancy (B : Set X) (w : CandidateConfiguration X) : ℝ :=
  ∑ i : Fin w.1, B.indicator (fun _ ↦ (1 : ℝ)) (w.2 i)

theorem measurable_candidateOccupancy (B : Set X) (hB : MeasurableSet B) :
    Measurable (candidateOccupancy B) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  have h : Measurable (fun u : Fin n → X ↦
      ∑ i : Fin n, B.indicator (fun _ ↦ (1 : ℝ)) (u i)) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_const.indicator hB).comp (measurable_pi_apply i)
  exact h hS

/-- Exact positive exponential moment of the Poisson occupancy. -/
theorem lintegral_exp_candidateOccupancy (r : ℝ≥0) (B : Set X) (hB : MeasurableSet B)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (θ * candidateOccupancy B w)) ∂poissonCandidates μ r) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * μ.real B * (Real.exp θ - 1))) := by
  let g : X → ℝ≥0∞ := B.indicator (fun _ ↦ ENNReal.ofReal (Real.exp θ - 1))
  let f : X → ℝ≥0∞ := fun x ↦ 1 + g x
  have hg : Measurable g := measurable_const.indicator hB
  have hf : Measurable f := measurable_const.add hg
  have h₀ : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hθ)
  have hIntegral : (∫⁻ x, f x ∂μ) = 1 + ENNReal.ofReal (Real.exp θ - 1) * μ B := by
    change (∫⁻ x, 1 + g x ∂μ) = _
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact congrArg (1 + ·) (lintegral_indicator_const hB _)
  have hFin : (∫⁻ x, f x ∂μ) ≠ ∞ := by
    rw [hIntegral]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)⟩
  have hProduct (w : CandidateConfiguration X) :
      (∏ i : Fin w.1, f (w.2 i)) =
        ENNReal.ofReal (Real.exp (θ * candidateOccupancy B w)) := by
    have hPoint (x : X) :
        f x = ENNReal.ofReal (Real.exp (θ * B.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      by_cases hx : x ∈ B
      · simp only [f, g, indicator_of_mem hx, mul_one]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h₀]
        ring_nf
      · simp [f, g, hx]
    simp_rw [hPoint]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
    simp [candidateOccupancy, Finset.mul_sum]
  simp_rw [← hProduct]
  rw [lintegral_poissonCandidates_product μ r f hf hFin, hIntegral,
    ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)),
    ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_ofReal h₀]
  change ENNReal.ofReal (Real.exp ((r : ℝ) * (1 + (Real.exp θ - 1) * μ.real B - 1))) = _
  congr 2
  ring

/-- Chernoff bound for a cube's candidate count with the cube intensity
`r * μ B`. It applies at all interpolation intensities. -/
theorem poissonCandidates_occupancy_ge (r : ℝ≥0) (B : Set X) (hB : MeasurableSet B)
    (a : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    poissonCandidates μ r {w | a ≤ candidateOccupancy B w} ≤
      ENNReal.ofReal (Real.exp ((r : ℝ) * μ.real B * (Real.exp θ - 1) - θ * a)) := by
  let f : CandidateConfiguration X → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal (Real.exp (θ * (candidateOccupancy B w - a)))
  have hf : Measurable f :=
    (Real.continuous_exp.measurable.comp
      (((measurable_candidateOccupancy B hB).sub_const a).const_mul θ)).ennreal_ofReal
  have hUpper : ∀ w ∈ {w | a ≤ candidateOccupancy B w}, 1 ≤ f w := by
    intro w hw
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact Real.one_le_exp_iff.mpr (mul_nonneg hθ (sub_nonneg.mpr hw))
  calc
    _ ≤ ∫⁻ w, f w ∂poissonCandidates μ r := meas_le_lintegral₀ hf.aemeasurable hUpper
    _ = _ := by
      have hMul (w : CandidateConfiguration X) :
          f w = ENNReal.ofReal (Real.exp (-(θ * a))) *
            ENNReal.ofReal (Real.exp (θ * candidateOccupancy B w)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        dsimp [f]
        congr 2
        ring
      simp_rw [hMul]
      have hMeas : Measurable (fun w : CandidateConfiguration X ↦
          ENNReal.ofReal (Real.exp (θ * candidateOccupancy B w))) :=
        (Real.continuous_exp.measurable.comp
          ((measurable_candidateOccupancy B hB).const_mul θ)).ennreal_ofReal
      rw [lintegral_const_mul _ hMeas,
        lintegral_exp_candidateOccupancy μ r B hB hθ,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring

/-- The (L^4) occupancy cap for a cube of intensity at most (C L^2)
has the superexponential tail used in the weighted candidate count. -/
theorem poissonCandidates_occupancy_v9_tail (r : ℝ≥0) (B : Set X)
    (hB : MeasurableSet B) {L C : ℝ} (hL : 1 ≤ L)
    (hIntensity : (r : ℝ) * μ.real B ≤ C * L ^ 2)
    (hLarge : 2 * C ≤ L * Real.log L) :
    poissonCandidates μ r {w | L ^ 4 ≤ candidateOccupancy B w} ≤
      ENNReal.ofReal (Real.exp (-(L ^ 4 * Real.log L) / 2)) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLog := Real.log_nonneg hL
  apply (poissonCandidates_occupancy_ge μ r B hB (L ^ 4) hLog).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [Real.exp_log hL₀]
  have h₀ : (r : ℝ) * μ.real B * (L - 1) ≤ C * L ^ 3 := by
    calc
      _ ≤ (r : ℝ) * μ.real B * L :=
        mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
      _ ≤ (C * L ^ 2) * L := mul_le_mul_of_nonneg_right hIntensity hL₀.le
      _ = _ := by ring
  have h₁ := mul_le_mul_of_nonneg_right hLarge (pow_nonneg hL₀.le 3)
  nlinarith only [h₀, h₁]

private theorem lintegral_poissonCandidates_count_function (r : ℝ≥0) (a : ℕ → ℝ≥0∞) :
    (∫⁻ w, a w.1 ∂poissonCandidates μ r) = ∑' n, poissonPMF r n * a n := by
  let F : CandidateConfiguration X → ℝ≥0∞ := fun w ↦ a w.1
  have hF : Measurable F := by
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact (show Measurable (fun _ : Fin n → X ↦ a n) from measurable_const) hS
  change (∫⁻ w, F w ∂poissonCandidates μ r) = _
  rw [poissonCandidates, lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, lintegral_map hF (measurable_candidate_mk n)]
  change poissonPMF r n * (∫⁻ _ : Fin n → X, a n ∂Measure.pi (fun _ : Fin n ↦ μ)) = _
  rw [lintegral_const, measure_univ, mul_one]

private theorem poissonPMFReal_mul_succ (r : ℝ≥0) (n : ℕ) :
    poissonPMFReal r (n + 1) * ((n + 1 : ℕ) : ℝ) = (r : ℝ) * poissonPMFReal r n := by
  rw [poissonPMFReal, poissonPMFReal, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hn : (↑(n + 1) : ℝ) ≠ 0 := by positivity
  have hf : (↑n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem poissonPMFReal_first_moment (r : ℝ≥0) :
    HasSum (fun n : ℕ ↦ poissonPMFReal r n * (n : ℝ)) (r : ℝ) := by
  have hTail : HasSum (fun n : ℕ ↦ poissonPMFReal r (n + 1) * ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
    simp_rw [poissonPMFReal_mul_succ]
    simpa only [mul_one] using (poissonPMFRealSum r).mul_left (r : ℝ)
  simpa using (hasSum_nat_add_iff
    (f := fun n : ℕ ↦ poissonPMFReal r n * (n : ℝ)) 1).mp hTail

private theorem poissonPMF_first_moment (r : ℝ≥0) :
    (∑' n : ℕ, poissonPMF r n * (n : ℝ≥0∞)) = (r : ℝ≥0∞) := by
  have hCast (n : ℕ) : poissonPMF r n * (n : ℝ≥0∞) =
      ENNReal.ofReal (poissonPMFReal r n * (n : ℝ)) := by
    rw [ENNReal.ofReal_mul poissonPMFReal_nonneg, ENNReal.ofReal_natCast]
    rfl
  simp_rw [hCast]
  have hSum := poissonPMFReal_first_moment r
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n : ℕ ↦ mul_nonneg poissonPMFReal_nonneg (Nat.cast_nonneg n)) hSum.summable,
    hSum.tsum_eq, ENNReal.ofReal_coe_nnreal]

private theorem measurePreserving_pi_homogeneous_eval {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun u : Fin n → X ↦ u i) (Measure.pi (fun _ : Fin n ↦ μ)) μ := by
  classical
  refine ⟨measurable_pi_apply i, Measure.ext fun B hB ↦ ?_⟩
  have hSet : (fun u : Fin n → X ↦ u i) ⁻¹' B =
      Set.pi Set.univ (fun j : Fin n ↦ if j = i then B else Set.univ) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
    by_cases hj : j = i
    · subst j
      simpa using h
    · simp [hj]
  rw [Measure.map_apply (measurable_pi_apply i) hB, hSet, Measure.pi_pi,
    Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp

/-- Campbell's first-moment identity for the finite-volume Poisson draw
used by the physical screening schedule. -/
theorem lintegral_poissonCandidates_sum (r : ℝ≥0) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, ∑ i : Fin w.1, f (w.2 i) ∂poissonCandidates μ r) =
      (r : ℝ≥0∞) * ∫⁻ x, f x ∂μ := by
  let F : CandidateConfiguration X → ℝ≥0∞ := fun w ↦ ∑ i : Fin w.1, f (w.2 i)
  have hF : Measurable F := by
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet ((fun u : Fin n → X ↦ ∑ i : Fin n, f (u i)) ⁻¹' S)
    exact (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ hf.comp (measurable_pi_apply i)) hS
  have hI (n : ℕ) : (∫⁻ u : Fin n → X, ∑ i : Fin n, f (u i) ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      (n : ℝ≥0∞) * ∫⁻ x, f x ∂μ := by
    rw [lintegral_finset_sum (Finset.univ : Finset (Fin n))
      (f := fun i (u : Fin n → X) ↦ f (u i)) (fun i _ ↦ hf.comp (measurable_pi_apply i))]
    have hEval (i : Fin n) : (∫⁻ u : Fin n → X, f (u i) ∂Measure.pi (fun _ : Fin n ↦ μ)) = ∫⁻ x, f x ∂μ := by
      rw [← lintegral_map hf (measurable_pi_apply i), (measurePreserving_pi_homogeneous_eval μ i).map_eq]
    simp [hEval, nsmul_eq_mul]
  change (∫⁻ w, F w ∂poissonCandidates μ r) = _
  rw [poissonCandidates, lintegral_sum_measure]
  have hTerm (n : ℕ) : (∫⁻ w, F w ∂(poissonPMF r n •
      (Measure.pi fun _ : Fin n ↦ μ).map (candidateMk n))) =
      (poissonPMF r n * n) * ∫⁻ x, f x ∂μ := by
    rw [lintegral_smul_measure, lintegral_map hF (measurable_candidate_mk n)]
    change poissonPMF r n * (∫⁻ u : Fin n → X, ∑ i : Fin n, f (u i) ∂Measure.pi (fun _ : Fin n ↦ μ)) = _
    rw [hI, mul_assoc]
  simp_rw [hTerm]
  rw [ENNReal.tsum_mul_right, poissonPMF_first_moment]

/-- Exact count second moment used to discard the exceptional cubes
or histories by Cauchy–Schwarz. -/
theorem lintegral_sq_poissonCandidates_count (r : ℝ≥0) :
    (∫⁻ w, (w.1 : ℝ≥0∞) ^ 2 ∂poissonCandidates μ r) =
      (r : ℝ≥0∞) ^ 2 + r := by
  have hTerm (n : ℕ) : poissonPMFReal r (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2 =
      (r : ℝ) * (poissonPMFReal r n * n + poissonPMFReal r n) := by
    rw [pow_two, ← mul_assoc, poissonPMFReal_mul_succ, Nat.cast_succ]
    ring
  have hTail : HasSum (fun n : ℕ ↦ poissonPMFReal r (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2)
      ((r : ℝ) * ((r : ℝ) + 1)) := by
    simp_rw [hTerm]
    exact ((poissonPMFReal_first_moment r).add (poissonPMFRealSum r)).mul_left (r : ℝ)
  have hSum : HasSum (fun n : ℕ ↦ poissonPMFReal r n * (n : ℝ) ^ 2)
      ((r : ℝ) * ((r : ℝ) + 1)) := by
    simpa using (hasSum_nat_add_iff (f := fun n : ℕ ↦ poissonPMFReal r n * (n : ℝ) ^ 2)
      1).mp hTail
  have hCast (n : ℕ) : poissonPMF r n * (n : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal (poissonPMFReal r n * (n : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_mul poissonPMFReal_nonneg, ENNReal.ofReal_pow (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast]
    rfl
  rw [lintegral_poissonCandidates_count_function μ r (fun n ↦ (n : ℝ≥0∞) ^ 2)]
  simp_rw [hCast]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n : ℕ ↦ mul_nonneg poissonPMFReal_nonneg (sq_nonneg (n : ℝ)))
    hSum.summable, hSum.tsum_eq, mul_add, mul_one, ← pow_two,
    ENNReal.ofReal_add (sq_nonneg _) r.coe_nonneg,
    ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end FixedMass
