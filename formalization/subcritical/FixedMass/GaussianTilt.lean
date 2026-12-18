import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace CountertermShift

/-- Density of the standard normal law after translation by -a,
relative to the standard normal law. -/
def weight (a z : ℝ) : ℝ := Real.exp (-a * z - a^2 / 2)

theorem weight_pos (a z : ℝ) : 0 < weight a z := Real.exp_pos _

theorem continuous_weight (a : ℝ) : Continuous (weight a) := by
  unfold weight
  fun_prop

theorem integral_weight (a : ℝ) :
    ∫ z, weight a z ∂gaussianReal 0 1 = 1 := by
  have h := mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (Measure.map_id) (-a)
  simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul, neg_sq] at h
  simp only [weight, sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, h, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem integrable_weight (a : ℝ) : Integrable (weight a) (gaussianReal 0 1) := by
  by_contra hn
  exact one_ne_zero ((integral_weight a).symm.trans (integral_undef hn))

theorem weight_sq (a z : ℝ) :
    weight a z ^ 2 = Real.exp (a ^ 2) * weight (2 * a) z := by
  unfold weight
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Second moment of the Gaussian density ratio in Part I, Section 11.1. -/
theorem integral_weight_sq (a : ℝ) :
    (∫ z, weight a z ^ 2 ∂gaussianReal 0 1) = Real.exp (a ^ 2) := by
  simp_rw [weight_sq]
  rw [integral_const_mul, integral_weight, mul_one]

/-- A convergent shift gives a uniform bound for all sufficiently small cutoffs. -/
theorem eventually_integral_weight_sq_le {ι : Type*} {l : Filter ι} {a : ι → ℝ} {d : ℝ}
    (ha : Tendsto a l (𝓝 d)) :
    ∀ᶠ i in l, (∫ z, weight (a i) z ^ 2 ∂gaussianReal 0 1) ≤ Real.exp (d ^ 2) + 1 := by
  have ht := (Real.continuous_exp.tendsto (d ^ 2)).comp (ha.pow 2)
  filter_upwards [ht.eventually_lt_const (lt_add_one _)] with i hi
  rw [integral_weight_sq]
  exact hi.le

def cap (a : ℝ) (n : ℕ) (z : ℝ) : ℝ := min (weight a z) n

theorem continuous_cap (a : ℝ) (n : ℕ) : Continuous (cap a n) :=
  (continuous_weight a).min continuous_const

theorem cap_nonneg (a : ℝ) (n : ℕ) (z : ℝ) : 0 ≤ cap a n z :=
  le_min (weight_pos a z).le (Nat.cast_nonneg _)

theorem integrable_cap (a : ℝ) (n : ℕ) : Integrable (cap a n) (gaussianReal 0 1) := by
  refine (integrable_weight a).mono' (continuous_cap a n).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cap_nonneg _ _ _)]
  exact min_le_left _ _

theorem integral_cap_tendsto (a : ℝ) :
    Tendsto (fun n => ∫ z, cap a n z ∂gaussianReal 0 1) atTop (𝓝 1) := by
  rw [← integral_weight a]
  refine tendsto_integral_of_dominated_convergence (weight a)
    (fun n => (continuous_cap a n).aestronglyMeasurable) (integrable_weight a) ?_ ?_
  · intro n
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (cap_nonneg _ _ _)]
    exact min_le_left _ _
  · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (weight a z))]
      with n hn using (min_eq_left hn).symm

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- The error for a fixed cap has a limit as the shift varies. -/
theorem error_tendsto {a : ι → ℝ} {d : ℝ} (ha : Tendsto a l (𝓝 d)) (n : ℕ) :
    Tendsto (fun i => ∫ z, ‖weight (a i) z - cap d n z‖ ∂gaussianReal 0 1) l
      (𝓝 (1 - ∫ z, cap d n z ∂gaussianReal 0 1)) := by
  let c := cap d n
  let γ := gaussianReal 0 1
  let m (i : ι) (z : ℝ) := min (weight (a i) z) (c z)
  have hc : Integrable c γ := integrable_cap _ _
  have hm (i : ι) : Continuous (m i) := (continuous_weight _).min (continuous_cap _ _)
  have hb (i : ι) : ∀ᵐ z ∂γ, ‖m i z‖ ≤ c z := by
    refine ae_of_all _ fun z => ?_
    have hp : 0 ≤ m i z := le_min (weight_pos _ _).le (cap_nonneg _ _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact min_le_right _ _
  have ht : Tendsto (fun i => ∫ z, m i z ∂γ) l (𝓝 (∫ z, c z ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence c
      (Eventually.of_forall fun i => (hm i).aestronglyMeasurable)
      (Eventually.of_forall hb) hc (ae_of_all _ fun z => ?_)
    have hw : Tendsto (fun i => weight (a i) z) l (𝓝 (weight d z)) :=
      (show Continuous (fun t => weight t z) by unfold weight; fun_prop).continuousAt.tendsto.comp ha
    have hmin := hw.min (tendsto_const_nhds (x := c z))
    rw [min_eq_right (show c z ≤ weight d z from min_le_left _ _)] at hmin
    exact hmin
  have he (i : ι) : (∫ z, ‖weight (a i) z - c z‖ ∂γ) =
      1 + (∫ z, c z ∂γ) - 2 * ∫ z, m i z ∂γ := by
    have hi := hc.mono' (hm i).aestronglyMeasurable (hb i)
    have h (z : ℝ) : ‖weight (a i) z - c z‖ = weight (a i) z + c z - 2 * m i z := by
      rw [Real.norm_eq_abs]
      unfold m
      rcases le_total (weight (a i) z) (c z) with h|h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    simp_rw [h]
    have hj : Integrable (fun z => weight (a i) z + c z) γ := (integrable_weight _).add hc
    rw [integral_sub hj (hi.const_mul 2), integral_add (integrable_weight _) hc, integral_const_mul]
    rw [integral_weight]
  have h := tendsto_const_nhds (x := 1 + ∫ z, c z ∂γ) |>.sub (ht.const_mul 2)
  rw [show (1:ℝ) + (∫ z, c z ∂γ) - 2 * (∫ z, c z ∂γ) = 1 - ∫ z, c z ∂γ by ring] at h
  exact h.congr (fun i => (he i).symm)

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

theorem test_error (P : ProbabilityMeasure E) {Z : E → ℝ} (hZ : Continuous Z)
    (hP : (P : Measure E).map Z = gaussianReal 0 1) (f : BoundedContinuousFunction E ℝ) (a d : ℝ) (n : ℕ) :
    dist (∫ x, f x * weight a (Z x) ∂(P : Measure E))
      (∫ x, f x * cap d n (Z x) ∂(P : Measure E)) ≤
      ‖f‖ * ∫ z, ‖weight a z - cap d n z‖ ∂gaussianReal 0 1 := by
  have hw : Integrable (weight a) ((P : Measure E).map Z) := hP.symm ▸ integrable_weight a
  have hc : Integrable (cap d n) ((P : Measure E).map Z) := hP.symm ▸ integrable_cap d n
  have hm := f.continuous.aestronglyMeasurable (μ := (P : Measure E))
  have hb : ∃ C, ∀ x, ‖f x‖ ≤ C := ⟨_, f.norm_coe_le_norm⟩
  have hi := hw.comp_measurable hZ.measurable
  have hj := hc.comp_measurable hZ.measurable
  have h1 : Integrable (fun x => f x * weight a (Z x)) (P : Measure E) := hi.bdd_mul hm hb
  have h2 : Integrable (fun x => f x * cap d n (Z x)) (P : Measure E) := hj.bdd_mul hm hb
  have h3 : Integrable (fun x => ‖f‖ * ‖weight a (Z x) - cap d n (Z x)‖) (P : Measure E) :=
    (hi.sub hj).norm.const_mul _
  rw [dist_eq_norm, ← integral_sub h1 h2, ← hP,
    integral_map (f := fun z => ‖weight a z - cap d n z‖) hZ.measurable.aemeasurable (hw.sub hc).norm.aestronglyMeasurable,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (h1.sub h2).norm h3 ?_)
  intro x
  change ‖f x * weight a (Z x) - f x * cap d n (Z x)‖ ≤ _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)

/-- Weak convergence persists under a varying Gaussian change of measure.
The continuous coordinate Z has the same standard normal law for all measures. -/
theorem tendsto_weighted_integral
    {P : ι → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : Tendsto P l (𝓝 Q)) {Z : E → ℝ} (hZ : Continuous Z)
    (hP : ∀ᶠ i in l, (P i : Measure E).map Z = gaussianReal 0 1)
    (hQ : (Q : Measure E).map Z = gaussianReal 0 1)
    {a : ι → ℝ} {d : ℝ} (ha : Tendsto a l (𝓝 d)) (f : BoundedContinuousFunction E ℝ) :
    Tendsto (fun i => ∫ x, f x * weight (a i) (Z x) ∂(P i : Measure E)) l
      (𝓝 (∫ x, f x * weight d (Z x) ∂(Q : Measure E))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub (integral_cap_tendsto d)).const_mul ‖f‖
  rw [sub_self, mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (show 0 < ε/4 by positivity)).exists
  have hb (x : E) : ‖f x * cap d n (Z x)‖ ≤ ‖f‖ * n := by
    rw [norm_mul, Real.norm_eq_abs (cap _ _ _), abs_of_nonneg (cap_nonneg _ _ _)]
    exact mul_le_mul (f.norm_coe_le_norm _) (min_le_right _ _) (cap_nonneg _ _ _) (norm_nonneg _)
  let g : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => f x * cap d n (Z x), f.continuous.mul ((continuous_cap _ _).comp hZ)⟩
    (‖f‖ * n + ‖f‖ * n) (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hb x) (hb y)))
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g
  have ht' := (error_tendsto ha n).const_mul ‖f‖
  have htQ := (error_tendsto (l := (atTop : Filter ℕ)) (tendsto_const_nhds (x := d)) n).const_mul ‖f‖
  have hQ' : ‖f‖ * (∫ z, ‖weight d z - cap d n z‖ ∂gaussianReal 0 1) < ε/4 :=
    (htQ.eventually_lt_const hn).exists.choose_spec
  filter_upwards [hP, ht'.eventually_lt_const hn,
    Metric.tendsto_nhds.mp hg (ε/2) (by positivity)] with i hi hi' hgi
  let x := ∫ y, g y ∂(P i : Measure E)
  let y := ∫ z, g z ∂(Q : Measure E)
  refine (dist_triangle _ x _).trans_lt ?_
  have h1 := (test_error (P i) hZ hi f (a i) d n).trans_lt hi'
  have h2 := (test_error Q hZ hQ f d d n).trans_lt hQ'
  rw [dist_comm] at h2
  exact (add_lt_add h1 ((dist_triangle x y _).trans_lt (add_lt_add hgi h2))).trans_le (by linarith)

theorem shifted_density (a z : ℝ) :
    gaussianPDFReal (-a) 1 z = gaussianPDFReal 0 1 z * weight a z := by
  simp only [gaussianPDFReal, weight, NNReal.coe_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- A positive shift of the counterterm translates the noise by -a. -/
theorem integral_translate (a : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z, f (z - a) ∂gaussianReal 0 1) =
      ∫ z, f z * weight a z ∂gaussianReal 0 1 := by
  simp only [sub_eq_add_neg]
  rw [← integral_map (measurable_id'.add_const (-a)).aemeasurable hf.aestronglyMeasurable,
    gaussianReal_map_add_const, zero_add, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [shifted_density, smul_eq_mul, smul_eq_mul]
  ring

/-- Integrate a bounded measurable observable after a shift of the
independent standard normal coordinate. The other coordinates are unchanged. -/
theorem integral_translate_prod {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (a : ℝ)
    {F : S × ℝ → ℝ} (hF : Measurable F) (hb : ∃ C, ∀ x, ‖F x‖ ≤ C) :
    (∫ p, F (p.1, p.2 - a) ∂μ.prod (gaussianReal 0 1)) =
      ∫ p, F p * weight a p.2 ∂μ.prod (gaussianReal 0 1) := by
  let ν := μ.prod (gaussianReal 0 1)
  have hw : Integrable (weight a) (ν.map Prod.snd) := by
    change Integrable (weight a) (μ.prod (gaussianReal 0 1)).snd
    rw [Measure.snd_prod]
    exact integrable_weight a
  have hr : Integrable (fun p => F p * weight a p.2) ν :=
    (hw.comp_measurable measurable_snd).bdd_mul hF.aestronglyMeasurable hb
  obtain ⟨C,hC⟩ := hb
  have hl : Integrable (fun p : S × ℝ => F (p.1, p.2 - a)) ν :=
    (integrable_const C).mono'
      (hF.comp (measurable_fst.prodMk (measurable_snd.sub_const a))).aestronglyMeasurable
      (ae_of_all _ fun _ => hC _)
  rw [integral_prod _ hl, integral_prod _ hr]
  exact integral_congr_ae (ae_of_all _ fun s =>
    integral_translate a (f := fun z => F (s,z)) (hF.comp (measurable_const.prodMk measurable_id)))

/-- Use a product decomposition of the random input on its original space. -/
theorem integral_translate_of_decomposition {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    {μ : Measure S} [IsProbabilityMeasure μ] {R : Ω → S} {Z : Ω → ℝ}
    (h : MeasurePreserving (fun ω => (R ω, Z ω)) P (μ.prod (gaussianReal 0 1)))
    (a : ℝ) {F : S × ℝ → ℝ} (hF : Measurable F) (hb : ∃ C, ∀ x, ‖F x‖ ≤ C) :
    (∫ ω, F (R ω, Z ω - a) ∂P) = ∫ ω, F (R ω, Z ω) * weight a (Z ω) ∂P := by
  have ht := integral_translate_prod μ a hF hb
  have hm : Measurable (fun p : S × ℝ => F (p.1, p.2 - a)) :=
    hF.comp (measurable_fst.prodMk (measurable_snd.sub_const a))
  have hw : Measurable (fun p : S × ℝ => F p * weight a p.2) :=
    hF.mul ((continuous_weight a).measurable.comp measurable_snd)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map h.measurable.aemeasurable hw.aestronglyMeasurable] at ht
  exact ht

end CountertermShift
