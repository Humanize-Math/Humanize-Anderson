import FixedMass.QuadraticTightnessProkhorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian

/-!
# Scalar tightness from characteristic functions

Gaussian averaging of the characteristic functions gives bounded continuous
tests of the scalar law. The test deficit controls the probability of exceeding
the reciprocal of its scale.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace FixedMass

noncomputable section

private def gaussianDamping (r x : ℝ) : ℝ := Real.exp (-(r * x) ^ 2 / 2)

private theorem gaussianDamping_le_one (r x : ℝ) : gaussianDamping r x ≤ 1 := by
  unfold gaussianDamping
  rw [← Real.exp_zero, Real.exp_le_exp]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

private theorem gaussianDamping_norm (r x : ℝ) : ‖gaussianDamping r x‖ ≤ 1 :=
  (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (Real.exp_pos _).le).trans_le
    (gaussianDamping_le_one r x))

private theorem gaussianDamping_continuous (r : ℝ) : Continuous (gaussianDamping r) := by
  unfold gaussianDamping
  fun_prop

private def gaussianAverage (μ : Measure ℝ) (r : ℝ) : ℝ :=
  ∫ x, gaussianDamping r x ∂μ

private theorem gaussianAverage_eq_average_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) :
    ((gaussianAverage μ r : ℝ) : ℂ) = ∫ y, charFun μ (r * y) ∂gaussianReal 0 1 := by
  let F (z : ℝ × ℝ) := Complex.exp ((((r * z.1) * z.2 : ℝ) : ℂ) * Complex.I)
  have hF : Integrable F ((gaussianReal 0 1).prod μ) := by
    apply (integrable_const (1 : ℝ)).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp [F]
      fun_prop
    · exact ae_of_all _ fun z ↦ (Complex.norm_exp_ofReal_mul_I _).le
  have hInner (x : ℝ) :
      (∫ y, F (y, x) ∂gaussianReal 0 1) = (gaussianDamping r x : ℂ) := by
    simp only [F]
    have hPhase (y : ℝ) : (r * y) * x = (r * x) * y := by ring
    simp_rw [hPhase, Complex.ofReal_mul (r * x)]
    rw [← charFun_apply_real, charFun_gaussianReal]
    unfold gaussianDamping
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [gaussianAverage, ← integral_complex_ofReal]
  simp_rw [← hInner]
  have hFswap : Integrable (uncurry fun x y ↦ F (y, x)) (μ.prod (gaussianReal 0 1)) := hF.swap
  rw [integral_integral_swap hFswap]
  congr with y

private theorem gaussianAverage_tendsto_zero_scale
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (gaussianAverage μ) (𝓝 0) (𝓝 1) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (0 : ℝ))
    (F := gaussianDamping) (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun r ↦ (gaussianDamping_continuous r).aestronglyMeasurable)
    (Eventually.of_forall fun r ↦ ae_of_all _ (gaussianDamping_norm r))
    (integrable_const 1) (ae_of_all _ fun x ↦ ?_)
  · simpa [gaussianAverage, integral_const, measureReal_def] using h
  · have hc : Continuous (fun r ↦ gaussianDamping r x) := by
      unfold gaussianDamping
      fun_prop
    simpa [gaussianDamping] using (hc.continuousAt (x := (0 : ℝ))).tendsto

private theorem gaussianAverage_tendsto_of_charFun
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hChar : ∀ t, Tendsto (fun i ↦ charFun (μ i : Measure ℝ) t) l
      (𝓝 (charFun (ν : Measure ℝ) t))) (r : ℝ) :
    Tendsto (fun i ↦ gaussianAverage (μ i : Measure ℝ) r) l
      (𝓝 (gaussianAverage (ν : Measure ℝ) r)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianReal 0 1) (F := fun i y ↦ charFun (μ i : Measure ℝ) (r * y))
    (f := fun y ↦ charFun (ν : Measure ℝ) (r * y)) (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun i ↦ (measurable_charFun.comp
      (measurable_const.mul measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun i ↦ ae_of_all _ fun y ↦ norm_charFun_le_one (r * y))
    (integrable_const 1) (ae_of_all _ fun y ↦ hChar (r * y))
  simp_rw [← gaussianAverage_eq_average_charFun] at h
  simpa only [Function.comp_apply, Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp h

private def dampingDeficit : ℝ := 1 - Real.exp (-1 / 2)

private theorem dampingDeficit_pos : 0 < dampingDeficit := by
  unfold dampingDeficit
  have : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

private theorem scalarTail_le_gaussianAverage (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    dampingDeficit * μ.real {x | r⁻¹ < |x|} ≤ 1 - gaussianAverage μ r := by
  let S : Set ℝ := {x | r⁻¹ < |x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (continuous_abs.measurable)
  have hD : Integrable (gaussianDamping r) μ := (integrable_const (1 : ℝ)).mono'
    (gaussianDamping_continuous r).aestronglyMeasurable
    (ae_of_all _ (gaussianDamping_norm r))
  have hInd := ((integrable_const dampingDeficit).integrableOn).integrable_indicator hS (μ := μ)
  have hInt : (∫ x, S.indicator (fun _ ↦ dampingDeficit) x ∂μ) ≤
      ∫ x, 1 - gaussianDamping r x ∂μ := by
    refine integral_mono hInd ((integrable_const 1).sub hD) fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
      have hh : 1 < r * |x| := (inv_lt_iff_one_lt_mul₀' hr).mp hx
      have hSquare : 1 ≤ (r * x) ^ 2 := by
        rw [← sq_abs (r * x), abs_mul, abs_of_pos hr]
        nlinarith
      unfold dampingDeficit gaussianDamping
      exact sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
    · simp only [indicator_of_not_mem hx]
      exact sub_nonneg.mpr (gaussianDamping_le_one r x)
  rwa [integral_indicator_const _ hS, smul_eq_mul, mul_comm, integral_sub (integrable_const 1) hD,
    integral_const, measureReal_def (s := univ), measure_univ, ENNReal.toReal_one, one_smul] at hInt

/-- Real laws with pointwise convergent characteristic functions have
eventually arbitrarily small tails outside bounded intervals. -/
theorem scalarProbabilityMeasure_eventually_tail_of_charFun
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hChar : ∀ t, Tendsto (fun i ↦ charFun (μ i : Measure ℝ) t) l
      (𝓝 (charFun (ν : Measure ℝ) t))) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in l, (μ i : Measure ℝ).real {x | R < |x|} ≤ η := by
  have hGap : 0 < dampingDeficit * η := mul_pos dampingDeficit_pos hη
  obtain ⟨ε, hε, hNear⟩ := Metric.tendsto_nhds.mp
    (gaussianAverage_tendsto_zero_scale (ν : Measure ℝ)) (dampingDeficit * η) hGap
    |> Metric.eventually_nhds_iff.mp
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hNearZero : dist r 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    dsimp [r]
    linarith
  have hTarget := hNear (y := r) hNearZero
  rw [Real.dist_eq] at hTarget
  have hTarget' : 1 - dampingDeficit * η < gaussianAverage (ν : Measure ℝ) r := by
    linarith [(abs_lt.mp hTarget).1]
  refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
  filter_upwards [(gaussianAverage_tendsto_of_charFun μ ν hChar r).eventually
    (Ioi_mem_nhds hTarget')] with i hi
  refine le_of_lt ((mul_lt_mul_left dampingDeficit_pos).mp ?_)
  have hTail := scalarTail_le_gaussianAverage (μ i : Measure ℝ) hr
  have hTest : 1 - dampingDeficit * η < gaussianAverage (μ i : Measure ℝ) r := hi
  exact hTail.trans_lt (by linarith)

/-- Scalar weak tightness along a sequence, stated in the measure-real tail
form used for the Baire argument. -/
theorem scalarProbabilityMeasure_uniform_tail_of_charFun
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hChar : ∀ t, Tendsto (fun i ↦ charFun (μ i : Measure ℝ) t) atTop
      (𝓝 (charFun (ν : Measure ℝ) t))) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, ∀ i, (μ i : Measure ℝ).real {x | (M : ℝ) < |x|} ≤ η := by
  obtain ⟨R, _, hR⟩ := scalarProbabilityMeasure_eventually_tail_of_charFun μ ν hChar hη
  have hSet : (Icc (-R) R)ᶜ = {x : ℝ | R < |x|} := by
    ext x
    change (¬ (-R ≤ x ∧ x ≤ R)) ↔ R < |x|
    rw [← abs_le, not_le]
  have hTail : ∀ᶠ i in atTop, (μ i : Measure ℝ) (Icc (-R) R)ᶜ ≤ ENNReal.ofReal η := by
    rw [hSet]
    filter_upwards [hR] with i hi
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ i : Measure ℝ) _)]
    exact ENNReal.ofReal_le_ofReal hi
  obtain ⟨L, _, hL, hμ⟩ := probabilityMeasure_uniform_compact_of_eventually μ
    (ENNReal.ofReal_pos.mpr hη) isCompact_Icc hTail
  obtain ⟨R', hLsub⟩ := hL.isBounded.subset_ball (0 : ℝ)
  obtain ⟨M, hM⟩ := exists_nat_gt R'
  refine ⟨M, fun i ↦ ?_⟩
  have hSub : {x : ℝ | (M : ℝ) < |x|} ⊆ Lᶜ := by
    intro x hx hxL
    have hxR := hLsub hxL
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hxR
    exact lt_asymm (hxR.trans hM) hx
  exact (measureReal_mono hSub).trans (ENNReal.toReal_le_of_le_ofReal hη.le (hμ i))

end
end FixedMass
