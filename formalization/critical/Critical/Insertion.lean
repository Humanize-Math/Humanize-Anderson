import Mathlib.Probability.Integration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Resampled cells and spectral counting, §§5.5–6.3

A single reference law is used for the overlap estimate.  In particular
the cost of an insertion is not multiplied by the number of cells.
-/

noncomputable section
namespace Critical.Insertion
open MeasureTheory ProbabilityTheory Set Filter

variable {Ω T ι : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure T}

private theorem sum_bound (s : Finset ι) (w : ι → T → ℝ) (B : T → ℝ)
    (hi : ∀ i ∈ s, Integrable (w i) ν) (hB : Integrable B ν)
    (hover : ∀ t, ∑ i ∈ s, w i t ≤ B t) :
    ∑ i ∈ s, ∫ t, w i t ∂ν ≤ ∫ t, B t ∂ν := by
  rw [← integral_finset_sum s hi]
  exact integral_mono (integrable_finset_sum s hi) hB hover

omit [IsProbabilityMeasure μ] in
/-- Drop the restrictions on the nonnegative majorant, then use independence
at *one* site before summing. The refreshed copies need not be independent of
one another, and the `D i` need not be mutually independent. -/
theorem resampled_sum (s : Finset ι) (D : ι → Set Ω) (T' : ι → Ω → T)
    (w : ι → T → ℝ) (B : T → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hD : ∀ i ∈ s, MeasurableSet (D i))
    (hT : ∀ i ∈ s, Measurable (T' i)) (hlaw : ∀ i ∈ s, μ.map (T' i) = ν)
    (hind : ∀ i ∈ s, IndepFun ((D i).indicator (fun _ => (1 : ℝ))) (T' i) μ)
    (hprob : ∀ i ∈ s, μ.real (D i) ≤ p)
    (hw : ∀ i ∈ s, Measurable (w i)) (hi : ∀ i ∈ s, Integrable (w i) ν)
    (hn : ∀ i ∈ s, ∀ t, 0 ≤ w i t) (hB : Integrable B ν)
    (hover : ∀ t, ∑ i ∈ s, w i t ≤ B t) :
    ∑ i ∈ s, (∫ ω, (D i).indicator (fun _ => (1 : ℝ)) ω * w i (T' i ω) ∂μ) ≤
      p * ∫ t, B t ∂ν := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bound s w B hi hB hover) hp)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i h
  let U := (D i).indicator (fun _ => (1 : ℝ))
  have hU : Measurable U := measurable_const.indicator (hD i h)
  have he : IndepFun U (w i ∘ T' i) μ := (hind i h).comp measurable_id (hw i h)
  have hh := he.integral_mul hU.aestronglyMeasurable
    ((hw i h).comp (hT i h)).aestronglyMeasurable
  change (∫ ω, (D i).indicator (fun _ => (1 : ℝ)) ω * w i (T' i ω) ∂μ) =
    (∫ ω, (D i).indicator (fun _ => (1 : ℝ)) ω ∂μ) * ∫ ω, w i (T' i ω) ∂μ at hh
  have heq : (∫ ω, w i (T' i ω) ∂μ) = ∫ t, w i t ∂ν := by
    rw [← hlaw i h, integral_map (hT i h).aemeasurable (hw i h).aestronglyMeasurable]
  rw [hh, heq, integral_indicator_const _ (hD i h), smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_right (hprob i h) (integral_nonneg (hn i h))

/-- The factor 1/2 is the low-mode projection bound in (Tlow).
Only finitely many indices can reach the small interval off the clipping
event. The expectation bounds on the projected weights hold unconditionally. -/
theorem spectral_count (s : Finset ι) (near clip : Set Ω)
    (mass trace : ι → Ω → ℝ) (total : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ i ∈ s, Integrable (mass i) μ) (ht : ∀ i ∈ s, Integrable (trace i) μ)
    (hT : Integrable total μ) (hn : ∀ i ∈ s, ∀ ω, 0 ≤ mass i ω)
    (hcover : ∀ ω ∈ near, ω ∉ clip → ∃ i ∈ s, 1/2 ≤ mass i ω)
    (hcond : ∀ i ∈ s, (∫ ω, mass i ω ∂μ) ≤ a * ∫ ω, trace i ω ∂μ)
    (hover : ∀ ω, ∑ i ∈ s, trace i ω ≤ total ω) :
    μ.real near ≤ 2 * a * (∫ ω, total ω ∂μ) + μ.real clip := by
  let f := fun ω => ∑ i ∈ s, mass i ω
  have hpos : 0 ≤ᵐ[μ] f := Eventually.of_forall fun ω =>
    Finset.sum_nonneg fun i hi => hn i hi ω
  have hsub : near ⊆ {ω | 1/2 ≤ f ω} ∪ clip := by
    intro ω hω
    by_cases h : ω ∈ clip
    · exact Or.inr h
    obtain ⟨i,hi,hv⟩ := hcover ω hω h
    exact Or.inl (hv.trans (Finset.single_le_sum (f := fun i => mass i ω)
      (fun r hr => hn r hr ω) hi))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ le_rfl))
  have he : (∫ ω, f ω ∂μ) ≤ a * ∫ ω, total ω ∂μ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bound s trace total ht hT hover) ha)
    unfold f
    rw [integral_finset_sum s hm, Finset.mul_sum]
    exact Finset.sum_le_sum hcond
  have h := (mul_meas_ge_le_integral_of_nonneg hpos (integrable_finset_sum s hm) (1/2)).trans he
  linarith only [h]

/-- Control at an arbitrary Bernoulli parameter from the endpoint at
parameter one. The maximum is used only on the current interpolation. -/
private theorem interpolate {f g : ℝ → ℝ} {a e D : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ a * f t + e)
    (hend : f 1 + a * D + e ≤ D) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ f 1 + a * D + e := by
  have hc : ContinuousOn f (Icc 0 1) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hpos : 0 ≤ a * f x + e := (abs_nonneg _).trans (hg x hx)
  have hl : ∀ t ∈ Ico x 1, ‖g t‖ ≤ a * f x + e := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1,ht.2.le⟩
    rw [Real.norm_eq_abs]
    exact (hg t ht').trans (add_le_add (mul_le_mul_of_nonneg_left (hmax ht') ha) le_rfl)
  have hv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hf t ⟨hx.1.trans ht.1,ht.2⟩).hasDerivWithinAt) hl 1 (right_mem_Icc.mpr hx.2)
  rw [Real.norm_eq_abs] at hv
  have hu := hv.trans (mul_le_of_le_one_right hpos (sub_le_self 1 hx.1))
  have hd : f x ≤ D := by
    by_contra! h
    linarith only [hu, neg_le_abs (f 1 - f x), hend, mul_pos (sub_pos.mpr ha') (sub_pos.mpr h)]
  intro t ht
  have htx : f t ≤ f x := hmax ht
  linarith only [htx, hu, neg_le_abs (f 1 - f x), mul_le_mul_of_nonneg_left hd ha]

/-- At scale i, `f i t` is one plus the expected damped trace and `g i t`
its derivative along the diagonal Bernoulli interpolation. A and E bound
the cumulative relative and additive costs still to come.  This absorbs
the derivative costs from the last endpoint without any dependence on the
number of levels. -/
theorem trace_uniform (k : ℕ) (f g : ℕ → ℝ → ℝ) (A E : ℕ → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h0 : A 0 ≤ 1/2)
    (hA : Antitone A) (hE : Antitone E) (hn : ∀ i, 0 ≤ A i) (he : ∀ i, 0 ≤ E i)
    (hend : f k 0 ≤ M) (hjoin : ∀ i < k, f i 1 = f (i+1) 0)
    (hf : ∀ i < k, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f i) (g i t) t)
    (hg : ∀ i < k, ∀ t ∈ Icc (0 : ℝ) 1, |g i t| ≤
      (A i - A (i+1)) * f i t + (E i - E (i+1))) :
    ∀ i < k, ∀ t ∈ Icc (0 : ℝ) 1, f i t ≤ 2 * (M + E 0) := by
  let D := 2 * (M + E 0)
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (add_nonneg hM (he _))
  have htotal (i : ℕ) : M + A i * D + E i ≤ D := by
    have hi := mul_le_mul_of_nonneg_right ((hA (Nat.zero_le i)).trans h0) hD
    unfold D at hi ⊢
    linarith only [hi,hE (Nat.zero_le i)]
  have step (i : ℕ) (hi : i < k) (hpost : f (i+1) 0 ≤ M + A (i+1) * D + E (i+1)) :
      ∀ t ∈ Icc (0 : ℝ) 1, f i t ≤ M + A i * D + E i := by
    have ha := sub_nonneg.mpr (hA (Nat.le_succ i))
    have ha' : A i - A (i+1) < 1 := by
      linarith only [hn (i+1), (hA (Nat.zero_le i)).trans h0]
    have hb : f i 1 + (A i - A (i+1)) * D + (E i - E (i+1)) ≤ M + A i * D + E i := by
      rw [hjoin i hi]
      linarith only [hpost]
    intro t ht
    exact (interpolate ha ha' (hf i hi) (hg i hi) (hb.trans (htotal i)) t ht).trans hb
  have aux (i : ℕ) (hi : i ≤ k) : f i 0 ≤ M + A i * D + E i := by
    refine Nat.decreasingInduction
      (motive := fun r _ => f r 0 ≤ M + A r * D + E r) ?_ ?_ hi
    · intro r hr ih
      exact step r hr ih 0 (left_mem_Icc.mpr zero_le_one)
    · linarith only [hend,mul_nonneg (hn k) hD,he k]
  intro i hi t ht
  exact (step i hi (aux _ hi) t ht).trans (htotal i)

end Critical.Insertion
