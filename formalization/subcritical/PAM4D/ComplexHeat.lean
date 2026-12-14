import PAM4D.Contraction
import PAM4D.HeatFourier

/-!
# Complex-time Gaussian composition

In dimension four the complex Gaussian integral has an integer prefactor
power. Completing the quadratic form gives convolution without any branch
choice for that prefactor.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

private def complexSquareSum (x : Coordinates 4) : ℂ := ∑ j : Fin 4, (x j : ℂ) ^ 2

private theorem complexSquareSum_eq (x : Coordinates 4) :
    complexSquareSum x = (squareSum x : ℂ) := by
  simp only [complexSquareSum, squareSum, Complex.ofReal_sum, Complex.ofReal_pow]

private theorem complexSquareSum_sub (x y : Coordinates 4) :
    complexSquareSum (x - y) = complexSquareSum x + complexSquareSum y -
      2 * ∑ j : Fin 4, (x j : ℂ) * (y j : ℂ) := by
  unfold complexSquareSum
  simp only [Pi.sub_apply, Complex.ofReal_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem complexInv_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  exact div_pos hz (sq_pos_of_pos (norm_pos_iff.mpr hz0))

/-- Euclidean composition for arbitrary complex times with positive real
part. This is the Gaussian identity used on the angled heat path. -/
theorem complexHeat4_semigroup {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) (x : Coordinates 4) :
    (∫ y : Coordinates 4, complexHeat4 s (x - y) * complexHeat4 t y) = complexHeat4 (s + t) x := by
  let sa : ℂ := (4 * s)⁻¹
  let ta : ℂ := (4 * t)⁻¹
  let a := sa + ta
  let c : Fin 4 → ℂ := fun j => 2 * sa * (x j : ℂ)
  let p : ℂ := (((4 * Real.pi : ℝ) : ℂ) * s)⁻¹ ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * t)⁻¹ ^ 2
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hstRe : 0 < (s + t).re := by rw [Complex.add_re]; positivity
  have hst0 : s + t ≠ 0 := by intro h; simp [h] at hstRe
  have haRe : 0 < a.re := by
    rw [show a = sa + ta from rfl, Complex.add_re]
    apply add_pos <;> apply complexInv_re_pos
    · simpa [Complex.mul_re] using mul_pos (show (0 : ℝ) < 4 by norm_num) hs
    · simpa [Complex.mul_re] using mul_pos (show (0 : ℝ) < 4 by norm_num) ht
  have ha0 : a ≠ 0 := by intro h; simp [h] at haRe
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have haEq : a = (s + t) / (4 * s * t) := by
    dsimp [a, sa, ta]
    field_simp [hs0, ht0]
    ring
  have haInv : a⁻¹ = (4 * s * t) / (s + t) := by rw [haEq, inv_div]
  have hExpanded (y : Coordinates 4) :
      complexHeat4 s (x - y) * complexHeat4 t y =
        (p * Complex.exp (-sa * complexSquareSum x)) *
          Complex.exp (-a * ∑ j : Fin 4, (y j : ℂ) ^ 2 + ∑ j : Fin 4, c j * (y j : ℂ)) := by
    have hExponent : ((-(squareSum (x - y) / 4) : ℝ) : ℂ) * s⁻¹ +
          ((-(squareSum y / 4) : ℝ) : ℂ) * t⁻¹ =
        -sa * complexSquareSum x + (-a * complexSquareSum y + ∑ j : Fin 4, c j * (y j : ℂ)) := by
      simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, ← complexSquareSum_eq]
      rw [complexSquareSum_sub]
      simp only [c, mul_assoc, ← Finset.mul_sum, a, sa, ta, mul_inv]
      ring
    calc
      _ = p * Complex.exp (((-(squareSum (x - y) / 4) : ℝ) : ℂ) * s⁻¹ +
          ((-(squareSum y / 4) : ℝ) : ℂ) * t⁻¹) := by
        unfold complexHeat4 p
        rw [Complex.exp_add]
        ring
      _ = _ := by rw [hExponent, Complex.exp_add]; unfold p complexSquareSum; ring
  have hc : (∑ j : Fin 4, c j ^ 2) = (2 * sa) ^ 2 * complexSquareSum x := by
    simp only [c, mul_pow, complexSquareSum, Finset.mul_sum]
  have hRatio : (2 * sa) ^ 2 / (4 * a) = sa - (4 * (s + t))⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, haInv]
    dsimp [sa]
    field_simp [hs0, hst0]
    ring
  have hExponentFinal : -sa * complexSquareSum x + (∑ j : Fin 4, c j ^ 2) / (4 * a) =
      ((-(squareSum x / 4) : ℝ) : ℂ) * (s + t)⁻¹ := by
    rw [hc, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, ← complexSquareSum_eq]
    calc
      _ = (-sa + (2 * sa) ^ 2 / (4 * a)) * complexSquareSum x := by ring
      _ = _ := by rw [hRatio, mul_inv]; ring
  have hPrefactor : p * ((Real.pi : ℂ) / a) ^ 2 = (((4 * Real.pi : ℝ) : ℂ) * (s + t))⁻¹ ^ 2 := by
    unfold p
    push_cast
    rw [div_eq_mul_inv, haInv]
    field_simp [hs0, ht0, hst0, hπ, ha0]
    have h₄π : (4 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hπ
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero h₄π hs0))
      (pow_ne_zero _ (mul_ne_zero h₄π ht0))) (pow_ne_zero _ hst0))).mpr
    ring
  simp_rw [hExpanded]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sum_add haRe, Fintype.card_fin]
  have hpow : ((4 : ℕ) : ℂ) / 2 = ((2 : ℕ) : ℂ) := by norm_num
  rw [hpow, Complex.cpow_natCast]
  calc
    _ = (p * ((Real.pi : ℂ) / a) ^ 2) * Complex.exp
        (-sa * complexSquareSum x + (∑ j : Fin 4, c j ^ 2) / (4 * a)) := by
      rw [Complex.exp_add]
      ring
    _ = _ := by rw [hPrefactor, hExponentFinal]; rfl

theorem complexHeat4_measurable (z : ℂ) : Measurable (complexHeat4 z) := by
  unfold complexHeat4 squareSum
  fun_prop

private theorem positive_real_sector {z : ℂ} (hz : 0 < z.re) :
    ∃ κ : ℝ, 0 < κ ∧ 0 < ‖z‖ / κ ∧ z ≠ 0 ∧ κ * ‖z‖ ≤ z.re := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hn := norm_pos_iff.mpr hz0
  have hκ : 0 < z.re / ‖z‖ := div_pos hz hn
  exact ⟨z.re / ‖z‖, hκ, div_pos hn hκ, hz0, (div_mul_cancel₀ _ hn.ne').le⟩

theorem complexHeat4_integrable {z : ℂ} (hz : 0 < z.re) : Integrable (complexHeat4 z) := by
  obtain ⟨κ, hκ, ht, hz0, hSector⟩ := positive_real_sector hz
  exact ((euclideanHeat4_integrable ht).const_mul (κ⁻¹ ^ 2)).mono'
    (complexHeat4_measurable z).aestronglyMeasurable
    (Eventually.of_forall (complexHeat4_sector_bound hκ hz0 hSector))

private theorem complexGrid_neg (L : ℝ) (k : Grid 4) : gridPoint L (-k) = -(gridPoint L k) := by
  funext j
  simp [gridPoint]

theorem periodComplexHeat4_add_period (L : ℝ) (t : ℂ) (x : Coordinates 4) (k : Grid 4) :
    periodComplexHeat4 L t (x + gridPoint L k) = periodComplexHeat4 L t x := by
  unfold periodComplexHeat4
  simp_rw [add_assoc, ← gridPoint_add]
  exact (Equiv.addLeft k).tsum_eq (fun j : Grid 4 => complexHeat4 t (x + gridPoint L j))

theorem periodComplexHeat4_measurable {L : ℝ} (hL : 0 < L) {t : ℂ} (ht : 0 < t.re) :
    Measurable (periodComplexHeat4 L t) := by
  obtain ⟨κ, hκ, _, ht0, hSector⟩ := positive_real_sector ht
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Grid 4)))
    (f := fun S x => ∑ k ∈ S, complexHeat4 t (x + gridPoint L k))
    (fun S => Finset.measurable_sum S (fun k _ =>
      (complexHeat4_measurable t).comp (measurable_id.add_const (gridPoint L k)))) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact ((periodComplexHeat4_sector_bound hL hκ ht0 hSector x).1.of_norm).hasSum

private theorem periodComplexHeat4_norm_sum_uniform {L : ℝ} (hL : 0 < L) {t : ℂ}
    (ht : 0 < t.re) : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ x : Coordinates 4,
      (∑' k : Grid 4, ‖complexHeat4 t (x + gridPoint L k)‖ₑ) ≤ C := by
  obtain ⟨κ, hκ, ht', ht0, hSector⟩ := positive_real_sector ht
  obtain ⟨C, hC, hSup⟩ := periodHeat4_uniform
  let t' := ‖t‖ / κ
  let M := ENNReal.ofReal (κ⁻¹ ^ 2)
  refine ⟨M * (C * ENNReal.ofReal (t'⁻¹ ^ 2 + L⁻¹ ^ 4)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top), ?_⟩
  intro x
  calc
    _ ≤ ∑' k : Grid 4, M * ENNReal.ofReal (euclideanHeat4 t' (x + gridPoint L k)) := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (sq_nonneg κ⁻¹)]
      exact ENNReal.ofReal_le_ofReal (complexHeat4_sector_bound hκ ht0 hSector _)
    _ = M * periodHeat4 L t' x := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_left' (hSup hL ht' x) M

private theorem periodComplexHeat4_real_uniform {L : ℝ} (hL : 0 < L) {t : ℂ}
    (ht : 0 < t.re) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Coordinates 4, ‖periodComplexHeat4 L t x‖ ≤ C := by
  obtain ⟨κ, hκ, ht', ht0, hSector⟩ := positive_real_sector ht
  obtain ⟨C, hC, hSup⟩ := periodHeat4Real_uniform
  let t' := ‖t‖ / κ
  refine ⟨κ⁻¹ ^ 2 * (C * (t'⁻¹ ^ 2 + L⁻¹ ^ 4)), by positivity, ?_⟩
  intro x
  exact (periodComplexHeat4_sector_bound hL hκ ht0 hSector x).2.trans
    (mul_le_mul_of_nonneg_left (hSup hL ht' x) (sq_nonneg _))

/-- The actual periodized complex Gaussians satisfy the semigroup equation
on a fundamental cell. Both unfoldings are justified by absolute spatial
integrability and a uniform bound on the sum of absolute images. -/
theorem periodComplexHeat4_semigroup {L : ℝ} (hL : 0 < L) {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re)
    (x z : Coordinates 4) :
    (∫ y in periodCell L, periodComplexHeat4 L s (x - y) * periodComplexHeat4 L t (y - z)) =
      periodComplexHeat4 L (s + t) (x - z) := by
  let F : Coordinates 4 → ℂ := fun y => periodComplexHeat4 L s (x - y) * complexHeat4 t (y - z)
  let f : Grid 4 → Coordinates 4 → ℂ := fun k y =>
    complexHeat4 s ((x + gridPoint L k) - y) * complexHeat4 t (y - z)
  have hgMeas : Measurable (fun y => complexHeat4 t (y - z)) :=
    (complexHeat4_measurable t).comp (measurable_id.sub_const z)
  have hg : Integrable (fun y => complexHeat4 t (y - z)) volume :=
    ((measurePreserving_sub_right volume z).integrable_comp (complexHeat4_measurable t).aestronglyMeasurable).mpr
      (complexHeat4_integrable ht)
  have hFMeas : Measurable F := ((periodComplexHeat4_measurable hL hs).comp
    (measurable_const.sub measurable_id)).mul hgMeas
  obtain ⟨B, hB, hSup⟩ := periodComplexHeat4_real_uniform hL hs
  have hFInt : Integrable F := by
    refine (hg.norm.const_mul B).mono' hFMeas.aestronglyMeasurable ?_
    filter_upwards with y
    change ‖periodComplexHeat4 L s (x - y) * complexHeat4 t (y - z)‖ ≤ B * ‖complexHeat4 t (y - z)‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hSup (x - y)) (norm_nonneg _)
  have hShift (y : Coordinates 4) (k : Grid 4) :
      periodComplexHeat4 L s (x - (y + gridPoint L k)) = periodComplexHeat4 L s (x - y) := by
    rw [show x - (y + gridPoint L k) = x - y + gridPoint L (-k) by rw [complexGrid_neg]; abel,
      periodComplexHeat4_add_period]
  have hfMeas (k : Grid 4) : Measurable (f k) :=
    ((complexHeat4_measurable s).comp (measurable_const.sub measurable_id)).mul hgMeas
  obtain ⟨C, hC, hNorm⟩ := periodComplexHeat4_norm_sum_uniform hL hs
  have hFubini : (∑' k : Grid 4, ∫⁻ y, ‖f k y‖ₑ) ≠ ∞ := by
    rw [← lintegral_tsum (fun k => (hfMeas k).enorm.aemeasurable)]
    refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hC (hasFiniteIntegral_iff_enorm.mp hg.hasFiniteIntegral)))
    rw [← lintegral_const_mul C hgMeas.enorm]
    apply lintegral_mono
    intro y
    simp only [f, enorm_mul, show ∀ k : Grid 4, x + gridPoint L k - y = x - y + gridPoint L k from
      fun _ => by abel]
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_right' (hNorm (x - y)) _
  calc
    _ = ∫ y in periodCell L, ∑' k : Grid 4, F (y + gridPoint L k) := by
      apply integral_congr_ae
      filter_upwards with y
      unfold F
      simp_rw [hShift, show ∀ k : Grid 4, y + gridPoint L k - z = y - z + gridPoint L k from
        fun _ => by abel]
      exact tsum_mul_left.symm
    _ = ∫ y, F y := integral_complex_periodize hL hFMeas hFInt
    _ = ∫ y, ∑' k : Grid 4, f k y := by
      apply integral_congr_ae
      filter_upwards with y
      unfold F f periodComplexHeat4
      rw [← tsum_mul_right]
      apply tsum_congr
      intro k
      rw [show x - y + gridPoint L k = x + gridPoint L k - y by abel]
    _ = ∑' k : Grid 4, ∫ y, f k y :=
      integral_tsum (fun k => (hfMeas k).aestronglyMeasurable) hFubini
    _ = _ := by
      unfold periodComplexHeat4
      apply tsum_congr
      intro k
      rw [← integral_add_right_eq_self (f k) z]
      simp only [f, add_sub_cancel_right, show ∀ y : Coordinates 4,
        (x + gridPoint L k) - (y + z) = (x - z + gridPoint L k) - y from fun _ => by abel]
      exact complexHeat4_semigroup hs ht _

theorem periodComplexHeat4_ofReal (L t : ℝ) (x : Coordinates 4) :
    periodComplexHeat4 L (t : ℂ) x = (periodHeat4Real L t x : ℂ) := by
  unfold periodComplexHeat4 periodHeat4Real periodHeat4 periodize
  simp_rw [complexHeat4_ofReal, ← Complex.ofReal_tsum]
  congr 1
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => (ENNReal.toReal_ofReal (euclideanHeat4_nonneg t (x + gridPoint L k))).symm

theorem periodComplexHeat4_neg (L : ℝ) (t : ℂ) (x : Coordinates 4) :
    periodComplexHeat4 L t (-x) = periodComplexHeat4 L t x := by
  unfold periodComplexHeat4
  rw [← (Equiv.neg (Grid 4)).tsum_eq (f := fun k : Grid 4 => complexHeat4 t (-x + gridPoint L k))]
  apply tsum_congr
  intro k
  change complexHeat4 t (-x + gridPoint L (-k)) = _
  rw [complexGrid_neg, show -x + -gridPoint L k = -(x + gridPoint L k) by abel]
  unfold complexHeat4 squareSum
  simp only [Pi.neg_apply, neg_sq]

def compactTorusComplexHeat4 (L : ℝ) [Fact (0 < L)] (t : ℂ) (x : PAMTorus L) : ℂ :=
  periodComplexHeat4 L t (torusRepresentative4 L x)

@[simp] theorem compactTorusComplexHeat4_projection (L : ℝ) [Fact (0 < L)] (t : ℂ)
    (x : Coordinates 4) :
    compactTorusComplexHeat4 L t (torusProjection4 L x) = periodComplexHeat4 L t x := by
  obtain ⟨k, hk⟩ := torusProjection4_eq_lift L (torusProjection4_representative L (torusProjection4 L x))
  unfold compactTorusComplexHeat4
  rw [hk, periodComplexHeat4_add_period]

theorem compactTorusComplexHeat4_measurable (L : ℝ) [hL : Fact (0 < L)] {t : ℂ}
    (ht : 0 < t.re) : Measurable (compactTorusComplexHeat4 L t) :=
  (periodComplexHeat4_measurable hL.out ht).comp (torusRepresentative4_measurable L)

/-- Complex semigroup on the actual Haar torus. -/
theorem compactTorusComplexHeat4_semigroup (L : ℝ) [hL : Fact (0 < L)] {s t : ℂ}
    (hs : 0 < s.re) (ht : 0 < t.re) (x z : PAMTorus L) :
    (∫ y, compactTorusComplexHeat4 L s (x - y) * compactTorusComplexHeat4 L t (y - z)) =
      compactTorusComplexHeat4 L (s + t) (x - z) := by
  have hm : Measurable (fun y => compactTorusComplexHeat4 L s (x - y) *
      compactTorusComplexHeat4 L t (y - z)) :=
    ((compactTorusComplexHeat4_measurable L hs).comp (measurable_const.sub measurable_id)).mul
      ((compactTorusComplexHeat4_measurable L ht).comp (measurable_id.sub_const z))
  conv_lhs =>
    rw [← (torusProjection4_measurePreserving L).map_eq,
      integral_map (torusProjection4_measurePreserving L).measurable.aemeasurable hm.aestronglyMeasurable]
  let x₀ := torusRepresentative4 L x
  let z₀ := torusRepresentative4 L z
  have hpX : torusProjection4 L x₀ = x := torusProjection4_representative L x
  have hpZ : torusProjection4 L z₀ = z := torusProjection4_representative L z
  rw [← hpX, ← hpZ]
  simp_rw [← torusProjection4_sub, compactTorusComplexHeat4_projection]
  exact periodComplexHeat4_semigroup hL.out hs ht x₀ z₀

/-- A forward real heat factor may be removed from each endpoint on the
angled path. The reduced time remains in a fixed right-half-plane sector. -/
theorem angledHeat_shortTime_sector {u : ℂ} {s r δ b c : ℝ} (hu : ‖u‖ = 1) (hc : 0 < c)
    (hcu : c ≤ u.re) (hs : 0 < s) (hδ : 0 ≤ δ) (hr : r ^ 2 ≤ b ^ 2 * s)
    (hδb : 2 * δ * b ^ 2 ≤ c / 2) :
    let z := u * (s : ℂ) - (2 * δ * r ^ 2 : ℝ)
    0 < z.re ∧ c / 2 * s ≤ z.re ∧ ‖z‖ ≤ 2 * s ∧ c / 4 * ‖z‖ ≤ z.re := by
  dsimp only
  let z := u * (s : ℂ) - (2 * δ * r ^ 2 : ℝ)
  have hc' : c ≤ 1 := hcu.trans (hu ▸ Complex.re_le_norm u)
  have hcut : 2 * δ * r ^ 2 ≤ (c / 2) * s := by
    calc
      _ ≤ (2 * δ * b ^ 2) * s := by
        nlinarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * δ by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hδb hs.le
  have hLower : c / 2 * s ≤ z.re := by
    simp only [z, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    linarith [mul_le_mul_of_nonneg_right hcu hs.le]
  have hNorm : ‖z‖ ≤ 2 * s := by
    calc
      _ ≤ ‖u * (s : ℂ)‖ + ‖((2 * δ * r ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = s + 2 * δ * r ^ 2 := by
        rw [norm_mul, hu, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hs.le, abs_of_nonneg (by positivity), one_mul]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hc' hs.le]
  exact ⟨(mul_pos (by positivity) hs).trans_le hLower, hLower, hNorm,
    (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans (by linarith)⟩

/-- The averaged real heat factors add their two times to the complex
connector without changing its amplitude. -/
theorem periodComplexConnector_pair_smoothing {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    {θ : ℂ} (hθ : 0 < θ.re) (c : ℂ) (x y : Coordinates 4) :
    kernelSmoothing ((periodMeasure4 L).prod (periodMeasure4 L))
      (pairSmoothingKernel (torusHeat4 L t))
      (fun z : Coordinates 4 × Coordinates 4 => c * periodComplexHeat4 L θ (z.1 - z.2)) (x, y) =
      c * periodComplexHeat4 L (θ + 2 * (t : ℂ)) (x - y) := by
  let μ := periodMeasure4 L
  letI : IsFiniteMeasure μ := periodMeasure4_finite hL
  let p := periodComplexHeat4 L (t : ℂ)
  let q := periodComplexHeat4 L θ
  let f := fun z : Coordinates 4 × Coordinates 4 => p (x - z.1) * p (y - z.2) * q (z.1 - z.2)
  have ht' : 0 < (t : ℂ).re := ht
  have hp : Measurable p := periodComplexHeat4_measurable hL ht'
  have hq : Measurable q := periodComplexHeat4_measurable hL hθ
  have hf : Measurable f := (((hp.comp (measurable_const.sub measurable_fst)).mul
    (hp.comp (measurable_const.sub measurable_snd))).mul (hq.comp (measurable_fst.sub measurable_snd)))
  obtain ⟨A, hA, hpBound⟩ := periodComplexHeat4_real_uniform hL ht'
  obtain ⟨B, hB, hqBound⟩ := periodComplexHeat4_real_uniform hL hθ
  have hInt : Integrable f (μ.prod μ) := by
    refine (integrable_const (A * A * B)).mono' hf.aestronglyMeasurable ?_
    filter_upwards with z
    dsimp [f]
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hpBound _) (hpBound _) (norm_nonneg _) hA)
      (hqBound _) (norm_nonneg _) (mul_nonneg hA hA)
  have hDouble : (∫ z, f z ∂μ.prod μ) = periodComplexHeat4 L (θ + 2 * (t : ℂ)) (x - y) := by
    rw [integral_prod _ hInt]
    have hθt : 0 < (θ + (t : ℂ)).re := by rw [Complex.add_re]; positivity
    calc
      _ = ∫ u, p (x - u) * periodComplexHeat4 L (θ + (t : ℂ)) (u - y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with u
        calc
          _ = p (x - u) * (∫ v, q (u - v) * p (v - y) ∂μ) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards with v
            dsimp [f, p]
            rw [← neg_sub v y, periodComplexHeat4_neg]
            ring
          _ = _ := congrArg (p (x - u) * ·) (periodComplexHeat4_semigroup hL hθ ht' u y)
      _ = _ := by
        rw [show θ + 2 * (t : ℂ) = (t : ℂ) + (θ + (t : ℂ)) by ring]
        exact periodComplexHeat4_semigroup hL ht' hθt x y
  calc
    _ = c * (∫ z, f z ∂μ.prod μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      unfold pairSmoothingKernel torusHeat4
      dsimp [f, p, q]
      rw [periodComplexHeat4_ofReal, periodComplexHeat4_ofReal]
      ac_rfl
    _ = _ := congrArg (c * ·) hDouble

theorem angledHeat_connector_factorization {L s r δ : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hδ : 0 < δ) (u c : ℂ) (hθ : 0 < (u * (s : ℂ) - (2 * δ * r ^ 2 : ℝ)).re)
    (x y : Coordinates 4) :
    kernelSmoothing ((periodMeasure4 L).prod (periodMeasure4 L))
      (pairSmoothingKernel (torusHeat4 L (δ * r ^ 2)))
      (fun z : Coordinates 4 × Coordinates 4 =>
        c * periodComplexHeat4 L (u * (s : ℂ) - (2 * δ * r ^ 2 : ℝ)) (z.1 - z.2)) (x, y) =
      c * periodComplexHeat4 L (u * (s : ℂ)) (x - y) := by
  have h := periodComplexConnector_pair_smoothing hL (show 0 < δ * r ^ 2 by positivity) hθ c x y
  convert h using 3
  push_cast
  ring

/-- Fourier multiplier of the Euclidean heat kernel on the full open right
half-plane, with the normalization used on the angled path. -/
theorem complexHeat4_fourierMultiplier {t : ℂ} (ht : 0 < t.re) (ξ : Coordinates 4) :
    (∫ x, complexHeat4 t x * spatialCharacter ξ x) = Complex.exp (-t * (squareSum ξ : ℂ)) := by
  let a : ℂ := (4 * t)⁻¹
  let c : Fin 4 → ℂ := fun j => -Complex.I * (ξ j : ℂ)
  let pref := (((4 * Real.pi : ℝ) : ℂ) * t)⁻¹ ^ 2
  have hRe : 0 < a.re := by
    apply complexInv_re_pos
    simpa [Complex.mul_re] using mul_pos (show (0 : ℝ) < 4 by norm_num) ht
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hInv : a⁻¹ = 4 * t := inv_inv _
  have hCharacter (x : Coordinates 4) : (∑ j : Fin 4, c j * (x j : ℂ)) =
      -Complex.I * (∑ j : Fin 4, ((ξ j * x j : ℝ) : ℂ)) := by
    simp only [c, Complex.ofReal_mul, mul_assoc, Finset.mul_sum]
  have hf (x : Coordinates 4) : complexHeat4 t x * spatialCharacter ξ x =
      pref * Complex.exp (-a * ∑ j : Fin 4, (x j : ℂ) ^ 2 + ∑ j : Fin 4, c j * (x j : ℂ)) := by
    unfold complexHeat4 spatialCharacter pref
    rw [mul_assoc, ← Complex.exp_add, hCharacter]
    congr 2
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, ← complexSquareSum_eq,
      a, mul_inv, complexSquareSum]
    ring
  have hc : (∑ j : Fin 4, c j ^ 2) = -((squareSum ξ : ℝ) : ℂ) := by
    rw [squareSum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_pow, show c j ^ 2 = Complex.I ^ 2 * (ξ j : ℂ) ^ 2 by simp [c, mul_pow]]
    rw [Complex.I_sq, neg_one_mul]
  simp_rw [hf]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sum_add hRe, hc, Fintype.card_fin]
  have hpow : ((4 : ℕ) : ℂ) / 2 = ((2 : ℕ) : ℂ) := by norm_num
  rw [hpow, Complex.cpow_natCast]
  have hexp : -↑(squareSum ξ) / (4 * a) = -t * ↑(squareSum ξ) := by
    rw [div_eq_mul_inv, mul_inv, hInv]
    ring
  rw [hexp, ← mul_assoc]
  have hconst : pref * ((Real.pi : ℂ) / a) ^ 2 = 1 := by
    rw [div_eq_mul_inv, hInv]
    unfold pref
    push_cast
    field_simp [ht0, hπ]
    ring
  rw [hconst, one_mul]

/-- The multiplier survives periodization for the Fourier frequencies of
the physical torus. -/
theorem periodComplexHeat4_fourierMultiplier {L : ℝ} {t : ℂ} (hL : 0 < L) (ht : 0 < t.re)
    (k : Grid 4) :
    (∫ x in periodCell L, periodComplexHeat4 L t x * spatialCharacter (periodicFrequency L k) x) =
      Complex.exp (-t * (squareSum (periodicFrequency L k) : ℂ)) := by
  let ξ := periodicFrequency L k
  let f := fun x => complexHeat4 t x * spatialCharacter ξ x
  have hf : Measurable f := (complexHeat4_measurable t).mul (spatialCharacter_measurable ξ)
  have hInt : Integrable f := by
    refine (complexHeat4_integrable ht).norm.mono' hf.aestronglyMeasurable ?_
    filter_upwards with x
    dsimp [f]
    rw [norm_mul, spatialCharacter_norm, mul_one]
  have hLift (x : Coordinates 4) (j : Grid 4) : f (x + gridPoint L j) =
      complexHeat4 t (x + gridPoint L j) * spatialCharacter ξ x := by
    dsimp [f]
    rw [spatialCharacter_add, spatialCharacter_period hL.ne', mul_one]
  calc
    _ = ∫ x in periodCell L, ∑' j : Grid 4, f (x + gridPoint L j) := by
      apply integral_congr_ae
      filter_upwards with x
      simp_rw [hLift, tsum_mul_right]
      rfl
    _ = ∫ x, f x := integral_complex_periodize hL hf hInt
    _ = _ := complexHeat4_fourierMultiplier ht ξ

theorem compactTorusComplexHeat4_fourierMultiplier (L : ℝ) [hL : Fact (0 < L)] {t : ℂ}
    (ht : 0 < t.re) (k : Grid 4) :
    (∫ x, compactTorusComplexHeat4 L t x * compactTorusCharacter L k x) =
      Complex.exp (-t * (squareSum (periodicFrequency L k) : ℂ)) := by
  have hm : Measurable (fun x => compactTorusComplexHeat4 L t x * compactTorusCharacter L k x) :=
    (compactTorusComplexHeat4_measurable L ht).mul (compactTorusCharacter_measurable L k)
  conv_lhs =>
    rw [← (torusProjection4_measurePreserving L).map_eq,
      integral_map (torusProjection4_measurePreserving L).measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [compactTorusComplexHeat4_projection, compactTorusCharacter_projection]
  exact periodComplexHeat4_fourierMultiplier hL.out ht k

end PAM4D
