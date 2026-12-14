import PAM4D.PeriodLiftFourierIdentity
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace

/-! The angular localization multiplier has the decay needed for the
uniform Fourier lift for every Schwartz spatial weight. -/

open Function MeasureTheory VectorFourier
open scoped BigOperators ENNReal SchwartzMap

noncomputable section

namespace PAM4D

private def periodLiftDot (n : ℕ) :
    Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ :=
  ∑ j : Fin n, (ContinuousLinearMap.proj j : Coordinates n →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj j : Coordinates n →L[ℝ] ℝ)

private theorem periodLiftDot_apply {n : ℕ} (x u : Coordinates n) :
    periodLiftDot n x u = ∑ j, x j * u j := by
  simp [periodLiftDot, ContinuousLinearMap.sum_apply, smul_eq_mul]

private theorem periodLiftSpatialFourier_eq_fourierIntegral {n : ℕ}
    (η : Coordinates n → ℂ) (u : Coordinates n) :
    periodLiftSpatialFourier η u = VectorFourier.fourierIntegral Real.fourierChar volume
      (periodLiftDot n).toLinearMap₂ η ((-(2*Real.pi)⁻¹) • u) := by
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  unfold periodLiftCharacter
  rw [smul_eq_mul]
  congr 4
  change (∑ j, u j * x j) = -2 * Real.pi * periodLiftDot n x ((-(2*Real.pi)⁻¹) • u)
  rw [periodLiftDot_apply]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_left_comm ((-(2*Real.pi)⁻¹)), ← Finset.mul_sum]
  have h : (-2 * Real.pi) * (-(2*Real.pi)⁻¹) = 1 := by field_simp [Real.pi_ne_zero]
  rw [← mul_assoc, mul_comm (-(2*Real.pi)⁻¹) (-2*Real.pi), h, one_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

open scoped ContDiff in
theorem periodLiftSpatialFourier_contDiff {n : ℕ} (η : 𝓢(Coordinates n, ℂ)) :
    ContDiff ℝ ∞ (periodLiftSpatialFourier η) := by
  have hFourier : ContDiff ℝ ∞
      (VectorFourier.fourierIntegral Real.fourierChar volume (periodLiftDot n).toLinearMap₂ (η : Coordinates n → ℂ)) := by
    apply VectorFourier.contDiff_fourierIntegral (periodLiftDot n) (N := ⊤)
    intro r _
    simpa only [norm_iteratedFDeriv_zero] using η.integrable_pow_mul_iteratedFDeriv volume r 0
  have h := hFourier.comp (show ContDiff ℝ ∞ (fun x : Coordinates n => (-(2*Real.pi)⁻¹) • x) from
    contDiff_const.smul contDiff_id)
  have hEq : periodLiftSpatialFourier η =
      (VectorFourier.fourierIntegral Real.fourierChar volume (periodLiftDot n).toLinearMap₂ (η : Coordinates n → ℂ)) ∘
        (fun x : Coordinates n => (-(2*Real.pi)⁻¹) • x) := funext (periodLiftSpatialFourier_eq_fourierIntegral η)
  rwa [hEq]

private theorem periodLift_bracketSq_bounds {n : ℕ} (u : Coordinates n) :
    ‖u‖ ^ 2 ≤ ∑ j : Fin n, u j ^ 2 ∧ bracketSq u ≤ 1 + n * ‖u‖ ^ 2 := by
  have h : ‖u‖ ≤ Real.sqrt (∑ j : Fin n, u j ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ j))
  constructor
  · have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using hh
  · unfold bracketSq
    apply add_le_add_left
    calc
      _ ≤ ∑ _ : Fin n, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm u j) _
      _ = _ := by simp

theorem periodLiftSpatialFourier_schwartz_decay {n d : ℕ} (hd : 0 < d) (η : 𝓢(Coordinates n, ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u, ‖periodLiftSpatialFourier η u‖ ≤ A * periodLiftDecay d u := by
  let m := 2*d
  let c : ℝ := (2*Real.pi)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let B : ℝ := 2 ^ m * ∑ p ∈ Finset.range (0+1) ×ˢ Finset.range (m+1),
    ∫ x : Coordinates n, ‖x‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (η : Coordinates n → ℂ) x‖
  let D : ℝ := ∫ x : Coordinates n, ‖η x‖
  have hB : 0 ≤ B := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun p _ => integral_nonneg fun x => by positivity
  have hD : 0 ≤ D := integral_nonneg fun x => norm_nonneg _
  let A := (1 + (n : ℝ)) ^ d * (D + c⁻¹ ^ m * B)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,fun u => ?_⟩
  have huB : 0 < bracketSq u := by unfold bracketSq; positivity
  have hD₀ : ‖periodLiftSpatialFourier η u‖ ≤ D := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, periodLiftCharacter, Complex.norm_exp_ofReal_mul_I, one_mul, D]
  obtain ⟨hu₁,hu₂⟩ := periodLift_bracketSq_bounds u
  have hFourier : ‖u‖ ^ m * ‖periodLiftSpatialFourier η u‖ ≤ c⁻¹ ^ m * B := by
    by_cases hz : u = 0
    · subst u
      have hm : m ≠ 0 := by dsimp [m]; omega
      simp only [norm_zero, zero_pow hm, zero_mul]
      exact mul_nonneg (by positivity) hB
    have hQ : 0 < ‖u‖ ^ m := pow_pos (norm_pos_iff.mpr hz) _
    have hC : 0 < c ^ m := pow_pos hc _
    have hF := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le
      (L := periodLiftDot n) (μ := (volume : Measure (Coordinates n))) (K := 0) (N := ⊤)
      (η.smooth ⊤) (fun k j _ _ => η.integrable_pow_mul_iteratedFDeriv volume k j)
      (k := 0) (n := m) (by simp) (by simp) u ((-c) • u)
    rw [norm_iteratedFDeriv_zero] at hF
    have hDot : |periodLiftDot n u ((-c) • u)| = c * ∑ j, u j ^ 2 := by
      rw [periodLiftDot_apply]
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_left_comm (-c), ← Finset.mul_sum]
      rw [neg_mul, abs_neg, abs_of_nonneg
        (mul_nonneg hc.le (Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)))]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← periodLiftSpatialFourier_eq_fourierIntegral (η : Coordinates n → ℂ) u, hDot] at hF
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, zero_add] at hF
    have hF' : (c * ∑ j, u j ^ 2) ^ m * ‖periodLiftSpatialFourier η u‖ ≤ ‖u‖ ^ m * B := by
      simpa only [B, mul_assoc, mul_zero, zero_add] using hF
    have hcomp : (c * ‖u‖ ^ 2) ^ m * ‖periodLiftSpatialFourier η u‖ ≤ ‖u‖ ^ m * B :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hu₁ hc.le) _) (norm_nonneg _)).trans hF'
    apply le_of_mul_le_mul_left _ (mul_pos hC hQ)
    convert hcomp using 1
    · rw [mul_pow, pow_mul, pow_two]
      ring
    · calc
        c ^ m * ‖u‖ ^ m * (c⁻¹ ^ m * B) =
            (c ^ m * c⁻¹ ^ m) * (‖u‖ ^ m * B) := by ring
        _ = ‖u‖ ^ m * B := by
          rw [← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]
  have hBound : bracketSq u ^ d * ‖periodLiftSpatialFourier η u‖ ≤ A := by
    by_cases h : ‖u‖ ≤ 1
    · have hsq : ‖u‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg u) h 2
      have hB₀ : bracketSq u ≤ 1 + n :=
        hu₂.trans (by linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)])
      refine (mul_le_mul (pow_le_pow_left₀ huB.le hB₀ d) hD₀ (norm_nonneg _) (by positivity)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_add_of_nonneg_right (by positivity)
    · have hsq : 1 ≤ ‖u‖ ^ 2 := one_le_pow₀ (le_of_not_ge h)
      have hB₀ : bracketSq u ≤ (1+n) * ‖u‖ ^ 2 :=
        hu₂.trans (by linarith)
      calc
        _ ≤ ((1+n) * ‖u‖ ^ 2) ^ d * ‖periodLiftSpatialFourier η u‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ huB.le hB₀ d) (norm_nonneg _)
        _ = (1+n) ^ d * (‖u‖ ^ m * ‖periodLiftSpatialFourier η u‖) := by
          rw [mul_pow, ← pow_mul, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hFourier.trans (le_add_of_nonneg_left hD)) (by positivity)
  rw [periodLiftDecay, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos huB _)]
  exact (mul_comm _ _).trans_le hBound

theorem periodLiftSpatialFourier_measurable {n : ℕ} {η : Coordinates n → ℂ}
    (hη : Measurable η) : Measurable (periodLiftSpatialFourier η) := by
  have hC : Continuous (fun z : Coordinates n × Coordinates n => periodLiftCharacter z.1 z.2) := by
    unfold periodLiftCharacter
    fun_prop
  exact (hC.measurable.mul (hη.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem periodLiftSchwartz_pointwise_decay {n d : ℕ} (η : 𝓢(Coordinates n, ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u, ‖η u‖ ≤ A * periodLiftDecay d u := by
  let B₀ := SchwartzMap.seminorm ℝ 0 0 η
  let B₁ := SchwartzMap.seminorm ℝ (2*d) 0 η
  let A := (1 + (n : ℝ)) ^ d * (B₀+B₁)
  have hB₀ : 0 ≤ B₀ := apply_nonneg _ _
  have hB₁ : 0 ≤ B₁ := apply_nonneg _ _
  refine ⟨A, by dsimp [A]; positivity, fun u => ?_⟩
  have hB : 0 < bracketSq u := by unfold bracketSq; positivity
  have h₀ : ‖η u‖ ≤ B₀ := SchwartzMap.norm_le_seminorm ℝ _ _
  have h₁ : ‖u‖^(2*d) * ‖η u‖ ≤ B₁ := SchwartzMap.norm_pow_mul_le_seminorm ℝ _ _ _
  have hu := (periodLift_bracketSq_bounds u).2
  rw [periodLiftDecay, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hB _), mul_comm ‖η u‖]
  by_cases h : ‖u‖ ≤ 1
  · have hsq : ‖u‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg u) h 2
    have h₂ : bracketSq u ≤ 1 + n :=
      hu.trans (by linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)])
    exact mul_le_mul (pow_le_pow_left₀ hB.le h₂ d)
      (h₀.trans (le_add_of_nonneg_right hB₁)) (norm_nonneg _) (by positivity)
  · have hsq : 1 ≤ ‖u‖ ^ 2 := one_le_pow₀ (le_of_not_ge h)
    have h₂ : bracketSq u ≤ (1+n) * ‖u‖ ^ 2 := hu.trans (by linarith)
    calc
      _ ≤ ((1+n) * ‖u‖ ^ 2) ^ d * ‖η u‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le h₂ d) (norm_nonneg _)
      _ = (1+n)^d * (‖u‖^(2*d) * ‖η u‖) := by
        rw [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₁.trans (le_add_of_nonneg_left hB₀)) (by positivity)

/-- Every fixed Schwartz localization induces a period-uniform isotropic
norm bound on the explicit Fourier lift. -/
theorem periodLiftH7Fourier_schwartz_energy_bound (η : 𝓢(Coordinates 8, ℂ)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (a : ℝ → Grid 8 → ℂ), (∀ k, Measurable (fun σ => a σ k)) →
        (∀ᵐ σ ∂(volume : Measure ℝ), Summable (fun k => ‖a σ k‖ ^ 2)) →
        (∫⁻ z : ℝ × Coordinates 8, ENNReal.ofReal
            (‖periodLiftH7Fourier L (periodLiftSpatialFourier η) a z‖ ^ 2)
            ∂((volume : Measure ℝ).prod volume)) ≤
          C * ∫⁻ σ : ℝ, ∑' k, ENNReal.ofReal (‖a σ k‖ ^ 2) := by
  obtain ⟨A,hA,hG⟩ := periodLiftSpatialFourier_schwartz_decay (d := 9) (by decide) η
  obtain ⟨B,hB,h⟩ := periodLiftH7Fourier_energy_bound
  exact ⟨B * ENNReal.ofReal (A^2), ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top,
    fun L hL a ham ha => h L hL _ A hA (periodLiftSpatialFourier_measurable η.continuous.measurable)
      hG a ham ha⟩

end PAM4D
