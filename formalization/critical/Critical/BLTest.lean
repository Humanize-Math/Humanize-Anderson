import Critical.Tests
import Critical.Dyadic

/-!
Sections 2, 3 and 13. Transfer the bounded characteristic-function test from
the comparison law to the original law via the real bounded Lipschitz distance.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Critical

variable {X Z F : Type*} [MetricSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- The only metric estimate used for real-valued bounded Lipschitz tests. -/
def BLControl (P : X → ProbabilityMeasure Z) : Prop :=
  ∀ (x y : X) (f : Z → ℝ), Continuous f → (∀ z, |f z| ≤ 1) →
    (∀ z w, |f z - f w| ≤ dist z w) →
    |(∫ z, f z ∂(P x : Measure Z)) - (∫ z, f z ∂(P y : Measure Z))| ≤ dist x y

omit [NormedSpace ℝ Z] [OpensMeasurableSpace Z] in
theorem BLControl.scaled {P : X → ProbabilityMeasure Z} (h : BLControl P)
    (x y : X) {K : ℝ} (hK : 1 ≤ K) {f : Z → ℝ} (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ K) (hl : ∀ z w, |f z - f w| ≤ K * dist z w) :
    |(∫ z, f z ∂(P x : Measure Z)) - (∫ z, f z ∂(P y : Measure Z))| ≤ K * dist x y := by
  have hK' : 0 < K := by linarith
  have hh := h x y (fun z => f z / K) (hf.div_const K)
    (fun z => by rw [abs_div, abs_of_pos hK', div_le_iff₀ hK', one_mul]; exact hb z)
    (fun z w => by
      dsimp only
      rw [div_sub_div_same, abs_div, abs_of_pos hK', div_le_iff₀ hK', mul_comm]
      exact hl z w)
  rw [integral_div, integral_div, div_sub_div_same, abs_div, abs_of_pos hK',
      div_le_iff₀ hK', mul_comm] at hh
  exact hh

private theorem abs_sin_diff (x y : ℝ) :
    |Real.sin x - Real.sin y| ≤ |x-y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem abs_cos_diff (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ |x-y| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2)
    (Real.abs_sin_le_one _)) Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)).trans_eq ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem char_map_eq (μ : Measure Z) (A : Z →L[ℝ] ℝ) (s : ℝ) :
    charFun (μ.map A) s = ∫ z, Complex.exp (↑(s * A z) * Complex.I) ∂μ := by
  rw [charFun_apply_real, integral_map A.continuous.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [Complex.ofReal_mul]

private theorem char_parts (μ : Measure Z) [IsProbabilityMeasure μ] (A : Z →L[ℝ] ℝ) (s : ℝ) :
    (charFun (μ.map A) s).re = (∫ z, Real.cos (s * A z) ∂μ) ∧
    (charFun (μ.map A) s).im = (∫ z, Real.sin (s * A z) ∂μ) := by
  have hi : Integrable (fun z => Complex.exp (↑(s * A z) * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall ?_)
    exact fun z => (Complex.norm_exp_ofReal_mul_I _).le
  rw [char_map_eq]
  constructor
  · simpa [← Complex.exp_ofReal_mul_I_re] using (integral_re hi).symm
  · simpa [← Complex.exp_ofReal_mul_I_im] using (integral_im hi).symm

/-- Only the operator norm and the frequency enter the Lipschitz loss. -/
theorem BLControl.char_bound {P : X → ProbabilityMeasure Z} (h : BLControl P)
    (x y : X) (A : Z →L[ℝ] ℝ) {s K : ℝ} (hK : 1 ≤ K) (hs : |s| * ‖A‖ ≤ K) :
    ‖charFun ((P x : Measure Z).map A) s - charFun ((P y : Measure Z).map A) s‖ ≤
      2 * K * dist x y := by
  have hl (z w : Z) : |s * A z - s * A w| ≤ K * dist z w := by
    rw [← mul_sub, ← map_sub, abs_mul, dist_eq_norm]
    have ha : |A (z-w)| ≤ ‖A‖ * ‖z-w‖ := A.le_opNorm _
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg s)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, (char_parts _ _ _).1, (char_parts _ _ _).1,
    (char_parts _ _ _).2, (char_parts _ _ _).2, two_mul, add_mul]
  exact add_le_add
    (h.scaled x y hK (by fun_prop) (fun z => (Real.abs_cos_le_one _).trans hK)
      (fun z w => (abs_cos_diff _ _).trans (hl z w)))
    (h.scaled x y hK (by fun_prop) (fun z => (Real.abs_sin_le_one _).trans hK)
      (fun z w => (abs_sin_diff _ _).trans (hl z w)))

/-- Weak convergence and convergence in operator norm can be used jointly,
without any moment estimate on a real inverse. -/
theorem BLControl.continuous_char {P : X → ProbabilityMeasure Z} (h : BLControl P) (s : ℝ) :
    Continuous (fun z : (Z →L[ℝ] ℝ) × X =>
      charFun ((P z.2 : Measure Z).map z.1) s) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let μ := (P p.2 : Measure Z)
  have hc : Tendsto (fun z : (Z →L[ℝ] ℝ) × X => charFun (μ.map z.1) s) (𝓝 p)
      (𝓝 (charFun (μ.map p.1) s)) := by
    simp_rw [char_map_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Filter.Eventually.of_forall fun z => Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall fun w =>
        (Complex.norm_exp_ofReal_mul_I _).le) (integrable_const _) ?_
    refine Filter.Eventually.of_forall fun w => ?_
    exact (show Continuous (fun z : (Z →L[ℝ] ℝ) × X =>
      Complex.exp (↑(s * z.1 w) * Complex.I)) by fun_prop).tendsto p
  let K := fun z : (Z →L[ℝ] ℝ) × X => 1 + |s| * ‖z.1‖
  have hk : Continuous K := by unfold K; fun_prop
  have hd : Tendsto (fun z => 2 * K z * dist z.2 p.2) (𝓝 p) (𝓝 0) := by
    simpa using ((hk.tendsto p).const_mul 2).mul
      ((continuous_snd.tendsto p).dist (tendsto_const_nhds (x := p.2)))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim := hd.add (tendsto_iff_norm_sub_tendsto_zero.mp hc)
  rw [zero_add] at hlim
  refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) hlim
  refine (norm_sub_le_norm_sub_add_norm_sub _ (charFun (μ.map z.1) s) _).trans ?_
  exact add_le_add (h.char_bound z.2 p.2 z.1
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)) le_rfl

/-- The factor 3 in the comparison is harmless at any positive exponential rate. -/
theorem witness_budget {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (C : ℝ) :
    ∀ᶠ j in atTop, 3 * (2 * Real.exp (c * scale j / 2) *
      (C * Real.exp (-c * scale j))) < d / (scale j)^11 := by
  have ht : Tendsto (fun j => (scale j)^11 * Real.exp (-(c/2) * scale j))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(11 : ℕ)) (c/2)
        (by positivity)).comp scale_tendsto
  have ht' := ht.const_mul (6*C)
  rw [mul_zero] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds hd)] with j hj
  rw [lt_div_iff₀ (pow_pos (scale_pos j) _)]
  refine lt_of_eq_of_lt ?_ hj
  rw [show -(c/2) * scale j = c * scale j / 2 + -c * scale j by ring, Real.exp_add]
  ring

namespace Scheme

variable {I K : Type*} [TopologicalSpace F]
    (S : Scheme I K X) (T : F → X → ProbabilityMeasure ℝ)

/-- The compact family and the sign in D at a comparison point, with the
paper's frequency and operator-norm bound, imply the transfer-ready estimate. -/
theorem testEstimate_of_BL {P : X → ProbabilityMeasure Z} (hP : BLControl P)
    (A : F → Z →L[ℝ] ℝ) (hA : Continuous A)
    (hT : ∀ f x, (T f x : Measure ℝ) = (P x : Measure Z).map (A f))
    {c C : ℝ} (hc : 0 < c)
    (herror : ∀ᶠ j in atTop, S.error j ≤ C * Real.exp (-c * scale j))
    (hD : ∀ (i : ℕ → I) (a : ℕ → ℝ) (m : ℝ),
      Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop,
        ∃ B : Set F, IsCompact B ∧ (∀ f ∈ B, ‖A f‖ ≤ Real.exp (c * scale j / 2)) ∧
        ∀ᶠ n in atTop, ∃ f ∈ B,
          witness (phase T f (S.coarse j (S.data (i n) (a n) j)))
            ((scale j ^ 3)⁻¹) ≤ -(d / (scale j ^ 11))) :
    S.TestEstimate T := by
  intro i a m hi hm
  obtain ⟨d,hd,hB⟩ := hD i a m hi hm
  filter_upwards [herror, hB, witness_budget hc hd C,
    scale_tendsto.eventually (eventually_ge_atTop (2 : ℝ))] with j hj hBj hb hn
  obtain ⟨B,hcomp,hsize,hneg⟩ := hBj
  let t := (scale j ^ 3)⁻¹
  let M := Real.exp (c * scale j / 2)
  have hc' (s : ℝ) : Continuous (fun z : F × X => phase T z.1 z.2 s) := by
    simp only [phase, hT]
    exact (hP.continuous_char s).comp ((hA.comp continuous_fst).prodMk continuous_snd)
  refine ⟨B,t,d / (scale j ^ 11),2*M*(C*Real.exp (-c*scale j)),
    hcomp, hb, ?_, ?_, hneg⟩
  · exact Complex.continuous_im.comp ((hc' (2*t)).mul ((hc' t).star.pow 2))
  · intro f hf μ ν hμν
    have hm' : 1 ≤ M := Real.one_le_exp_iff.mpr (by have := scale_pos j; positivity)
    have h : ∀ s : ℝ, |s| ≤ 1 → ‖phase T f ν s - phase T f μ s‖ ≤
        2*M*(C*Real.exp (-c*scale j)) := by
      intro s hs
      simp only [phase, hT]
      exact (hP.char_bound ν μ (A f) hm'
        ((mul_le_of_le_one_left (norm_nonneg _) hs).trans (hsize f hf))).trans
        (mul_le_mul_of_nonneg_left (hμν.trans hj) (by linarith))
    have ht : 2*t ≤ 1 := by
      rw [show t = 1/(scale j ^ 3) by rw [one_div], ← mul_div_assoc,
        div_le_iff₀ (pow_pos (scale_pos j) _)]
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 3]
    have ht' : 0 < t := by unfold t; have := scale_pos j; positivity
    exact ⟨h t (by rw [abs_of_pos ht']; linarith),
      h (2*t) (by rw [abs_of_pos (by positivity)]; exact ht)⟩

omit [NormedSpace ℝ Z] [OpensMeasurableSpace Z] in
/-- Condition E in the original bounded Lipschitz norm. The approximation
rate and the accuracy of the mass readout may have different exponents. -/
theorem readout_of_BL {P : X → ProbabilityMeasure Z} (hP : BLControl P)
    (J : ℕ → Z → ℝ) (hJ : ∀ j, Continuous (J j))
    {c b C H : ℝ} (hc : 0 < c) (hb : 0 < b) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (herror : ∀ᶠ j in atTop, S.error j ≤ C * Real.exp (-c * scale j))
    (hbound : ∀ j z, |J j z| ≤ Real.exp (c * scale j / 2))
    (hlip : ∀ j z w, |J j z - J j w| ≤ Real.exp (c * scale j / 2) * dist z w)
    (hread : ∀ (i : ℕ → I) (a : ℕ → ℝ) (m : ℝ),
      Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        |(∫ z, J j z ∂(P (S.coarse j (S.data (i n) (a n) j)) : Measure Z)) -
          S.mass j (S.data (i n) (a n) j)| ≤ H * Real.exp (-b * scale j)) :
    S.Readout := by
  let L := fun j x => ∫ z, J j z ∂(P x : Measure Z)
  have hl (j) (x y : X) : |L j x - L j y| ≤ Real.exp (c * scale j / 2) * dist x y :=
    hP.scaled x y (Real.one_le_exp_iff.mpr (by have := scale_pos j; positivity))
      (hJ j) (hbound j) (hlip j)
  refine ⟨L, fun j => C * Real.exp (-(c/2)*scale j) + H * Real.exp (-b*scale j), ?_, ?_, ?_, ?_⟩
  · intro j
    apply LipschitzWith.continuous (K := ⟨Real.exp (c * scale j / 2), (Real.exp_pos _).le⟩)
    exact LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq]; exact hl j x y
  · simpa only [mul_zero, add_zero] using
      ((scale_exp_tendsto (show 0 < c/2 by positivity)).const_mul C).add
      ((scale_exp_tendsto hb).const_mul H)
  · filter_upwards [herror] with j hj
    intro x y he
    refine (hl j x y).trans ((mul_le_mul_of_nonneg_left (he.trans hj)
      (Real.exp_pos _).le).trans ?_)
    rw [show -(c/2) * scale j = c * scale j / 2 + -c * scale j by ring, Real.exp_add]
    exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right (by positivity))
  · intro i a m hi hm
    filter_upwards [hread i a m hi hm] with j hj
    exact hj.mono fun n hn => hn.trans (le_add_of_nonneg_left (by positivity))

end Scheme

end Critical
