import PAM4D.AngledHeatPath
import PAM4D.GaussianKernel
import PAM4D.TorusResidualInversion

/-!
# Deterministic mass-coordinate centering on the torus

The comparison keeps both massive Green factors in the resolvent identity.
Their frequency decay cancels the growth in the nonlinear mass estimate.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform InnerProductSpace Topology

noncomputable section

namespace PAM4D

def parabolicLaplaceLine (τ : ℝ) : ℂ := 1 + (τ : ℂ) * Complex.I

def parabolicAffineMass (β τ : ℝ) : ℂ := 1 + parabolicLaplaceLine τ / (β : ℂ)

theorem parabolicLaplaceLine_norm (τ : ℝ) :
    ‖parabolicLaplaceLine τ‖ = angularTimeBracket τ := by
  have hsq : ‖parabolicLaplaceLine τ‖ ^ 2 = 1 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [parabolicLaplaceLine, Complex.mul_re, Complex.mul_im, pow_two]
  rw [angularTimeBracket, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem parabolicLaplaceLine_re (τ : ℝ) : (parabolicLaplaceLine τ).re = 1 := by
  simp [parabolicLaplaceLine, Complex.mul_re]

private theorem angularTimeBracket_one_le (τ : ℝ) : 1 ≤ angularTimeBracket τ := by
  unfold angularTimeBracket
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg τ])

theorem parabolicLine_denominator_lower {m : ℂ} {τ a : ℝ} (ha : 0 ≤ a)
    (hm : ‖m - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2) :
    angularTimeBracket τ / 2 ≤ ‖m + (a : ℂ)‖ := by
  let z := parabolicLaplaceLine τ
  let d : ℂ := 1 + z + (a : ℂ)
  have hd : ‖z‖ ≤ ‖d‖ := by
    have hs : ‖z‖ ^ 2 ≤ ‖d‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, z, d, parabolicLaplaceLine,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        mul_one, sub_zero, zero_add, add_zero]
      nlinarith only [ha, sq_nonneg a]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp hs
  have htri : ‖d‖ ≤ ‖m + (a : ℂ)‖ + ‖m - (1 + z)‖ := by
    rw [show d = (m + (a : ℂ)) - (m - (1 + z)) by dsimp [d]; ring]
    exact norm_sub_le _ _
  have h := hd.trans htri
  rw [parabolicLaplaceLine_norm] at h
  linarith

theorem parabolicAffineMass_in_line_ball {β τ : ℝ}
    (hβ : (1 / 2 : ℝ) ≤ β) (hclose : |β - 1| ≤ (1 / 4 : ℝ)) :
    ‖parabolicAffineMass β τ - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2 := by
  have hp : 0 < β := by linarith
  have hb : (β : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show parabolicAffineMass β τ - (1 + parabolicLaplaceLine τ) =
      parabolicLaplaceLine τ * (((1 - β) / β : ℝ) : ℂ) by
    unfold parabolicAffineMass
    push_cast
    field_simp [hb]
    ring]
  rw [norm_mul, parabolicLaplaceLine_norm, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hp, abs_sub_comm 1]
  have h : |β - 1| / β ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith)
  have hτ : 0 ≤ angularTimeBracket τ := zero_le_one.trans (angularTimeBracket_one_le τ)
  exact (mul_le_mul_of_nonneg_left h hτ).trans_eq (by ring)

/-- The derivative rate in the mass coordinate yields the quadratic
frequency bound required by deterministic centering. -/
theorem parabolicMassCoordinate_line_error {D : ℂ → ℂ} {m : ℂ} {β τ η K : ℝ}
    (hβ : (1 / 2 : ℝ) ≤ β) (hη : η ≤ 1 / 2) (hK : 0 ≤ K)
    (hm : m + D m = 1 + parabolicLaplaceLine τ + D 1)
    (hLip : ‖D m - D (parabolicAffineMass β τ)‖ ≤ η * ‖m - parabolicAffineMass β τ‖)
    (hdiff : ∀ u : ℂ, 1 ≤ u.re → DifferentiableAt ℂ D u)
    (hRate : ∀ u : ℂ, 1 ≤ u.re → ‖1 + deriv D u - (β : ℂ)‖ ≤ K * (1 + ‖u‖)) :
    ‖m - parabolicAffineMass β τ‖ ≤ 16 * K * angularTimeBracket τ ^ 2 := by
  have hp : 0 < β := by linarith
  have hz : 0 ≤ (parabolicLaplaceLine τ).re := by rw [parabolicLaplaceLine_re]; norm_num
  have h := massCoordinate_error hp hK hz hm hLip hdiff hRate
  rw [parabolicLaplaceLine_norm] at h
  change (1 - η) * ‖m - parabolicAffineMass β τ‖ ≤ _ at h
  let b := angularTimeBracket τ
  have hb : 1 ≤ b := angularTimeBracket_one_le τ
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hr₀ : 0 ≤ b / β := div_nonneg hb₀ hp.le
  have hr : b / β ≤ 2 * b := (div_le_iff₀ hp).mpr (by nlinarith [mul_nonneg hb₀ (sub_nonneg.mpr hβ)])
  have hfinal : (1 / 2 : ℝ) * ‖m - parabolicAffineMass β τ‖ ≤ 8 * K * b ^ 2 := by
    calc
      _ ≤ (1 - η) * ‖m - parabolicAffineMass β τ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ K * (2 + b / β) * (b / β) := h
      _ ≤ K * (4 * b) * (2 * b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK) hr hr₀
          (mul_nonneg hK (mul_nonneg (by norm_num) hb₀))
      _ = _ := by ring
  change ‖m - parabolicAffineMass β τ‖ ≤ 16 * K * b ^ 2
  linarith

/-- Exact cancellation of the two inverse denominators on the parabolic
line in the mass-coordinate resolvent difference. -/
theorem parabolicMassCoordinate_multiplier_error {m m₀ : ℂ} {τ a D : ℝ}
    (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hm : ‖m - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2)
    (hm₀ : ‖m₀ - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2)
    (hMass : ‖m - m₀‖ ≤ D * angularTimeBracket τ ^ 2) :
    ‖(m + (a : ℂ))⁻¹ - (m₀ + (a : ℂ))⁻¹‖ ≤ 4 * D := by
  have h₁ := parabolicLine_denominator_lower ha hm
  have h₂ := parabolicLine_denominator_lower ha hm₀
  have hτ : 0 < angularTimeBracket τ := (zero_lt_one.trans_le (angularTimeBracket_one_le τ))
  have hn : 0 < angularTimeBracket τ / 2 := by positivity
  have hn₁ : m + (a : ℂ) ≠ 0 := norm_pos_iff.mp (hn.trans_le h₁)
  have hn₂ : m₀ + (a : ℂ) ≠ 0 := norm_pos_iff.mp (hn.trans_le h₂)
  have hprod : angularTimeBracket τ ^ 2 / 4 ≤ ‖m + (a : ℂ)‖ * ‖m₀ + (a : ℂ)‖ := by
    rw [show angularTimeBracket τ ^ 2 / 4 = (angularTimeBracket τ / 2) *
      (angularTimeBracket τ / 2) by ring]
    exact mul_le_mul h₁ h₂ hn.le (norm_nonneg _)
  rw [inv_sub_inv hn₁ hn₂, norm_div, norm_mul,
    show m₀ + (a : ℂ) - (m + (a : ℂ)) = m₀ - m by ring, norm_sub_rev]
  refine (div_le_iff₀ (mul_pos (hn.trans_le h₁) (hn.trans_le h₂))).mpr (hMass.trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left hprod hD]

/-- The pointwise bound applies to the actual torus Green kernels, through
their proved angled heat Fourier multipliers. -/
theorem torusAngledGreen_massCoordinate_fourier_error (L : ℝ) [Fact (0 < L)]
    {u v m m₀ : ℂ} {τ D : ℝ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m * u).re)
    (hv : ‖v‖ = 1) (hvRe : 0 < v.re) (hmv : 0 < (m₀ * v).re) (hD : 0 ≤ D)
    (hm : ‖m - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2)
    (hm₀ : ‖m₀ - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2)
    (hMass : ‖m - m₀‖ ≤ D * angularTimeBracket τ ^ 2) (k : Grid 4) :
    ‖(∫ x, angledResolventHeat4 L u m x * compactTorusCharacter L k x) -
        (∫ x, angledResolventHeat4 L v m₀ x * compactTorusCharacter L k x)‖ ≤ 4 * D := by
  rw [angledResolventHeat4_fourierMultiplier L hu huRe m hmu,
    angledResolventHeat4_fourierMultiplier L hv hvRe m₀ hmv]
  exact parabolicMassCoordinate_multiplier_error (squareSum_nonneg _) hD hm hm₀ hMass

/-- In the actual torus heat center, the prefactor β is absorbed exactly
into the affine Green multiplier after Laplace transformation. -/
theorem torusAffineHeatCenter_laplaceLine (L : ℝ) [Fact (0 < L)]
    {β : ℝ} (hβ : 0 < β) (τ : ℝ) (k : Grid 4) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(parabolicLaplaceLine τ) * (t : ℂ)) *
        (∫ x, ((β * torusMassiveHeat L (β * t) x : ℝ) : ℂ) * compactTorusCharacter L k x)) =
      (parabolicAffineMass β τ + (squareSum (periodicFrequency L k) : ℂ))⁻¹ := by
  let e := squareSum (periodicFrequency L k)
  let z := parabolicLaplaceLine τ
  have hz : 0 ≤ z.re := by dsimp [z]; rw [parabolicLaplaceLine_re]; norm_num
  have h := heatCenter_laplaceMode (z := z) (a := e) hz hβ (squareSum_nonneg _)
  refine (setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)).trans h
  have hi : (∫ x, ((β * torusMassiveHeat L (β * t) x : ℝ) : ℂ) * compactTorusCharacter L k x) =
      ((β * Real.exp (-(β * t)) : ℝ) : ℂ) *
        (∫ x, (compactTorusHeat4 L (β * t) x : ℂ) * compactTorusCharacter L k x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [torusMassiveHeat, Complex.ofReal_mul]
    ring
  rw [hi, compactTorusHeat4_fourierMultiplier L (mul_pos hβ ht) k]
  change Complex.exp (-z * (t : ℂ)) * (((β * Real.exp (-(β * t)) : ℝ) : ℂ) *
      Complex.exp (-((β * t * e : ℝ) : ℂ))) =
    (β : ℂ) * Complex.exp (-(z + (β : ℂ) * (1 + (e : ℂ))) * (t : ℂ))
  push_cast
  rw [show -(z + (β : ℂ) * (1 + (e : ℂ))) * (t : ℂ) =
      -z * (t : ℂ) + (-((β : ℂ) * (t : ℂ))) + -((β : ℂ) * (t : ℂ) * (e : ℂ)) by ring]
  simp only [Complex.exp_add]
  ring

/-- A translation-invariant symbol in the spatial Sobolev Fourier
coordinates. The input Fourier mode is indexed with the opposite sign
from the second endpoint of the kernel. -/
def torusDiagonalH5Coord (L : ℝ) (f : Grid 4 → ℂ) (kl : Grid 4 × Grid 4) : ℂ :=
  if kl.1 = kl.2 then (Real.sqrt (torusOperatorH5Weight L kl.1 kl.2) : ℂ) * f kl.1 else 0

private theorem torusDiagonalH5Weight_nonneg (L : ℝ) (k : Grid 4) :
    0 ≤ torusOperatorH5Weight L k k := by
  have h : 0 ≤ squareSum (periodicFrequency L k) := squareSum_nonneg _
  change 0 ≤ (1 + squareSum (periodicFrequency L k) + squareSum (periodicFrequency L k)) ^ (-5 : ℝ)
  exact Real.rpow_nonneg (by positivity) _

private theorem torusDiagonalH5Weight_le (L : ℝ) (k : Grid 4) :
    torusOperatorH5Weight L k k ≤ (1 + squareSum (periodicFrequency L k)) ^ (-5 : ℝ) := by
  have h : 0 ≤ squareSum (periodicFrequency L k) := squareSum_nonneg _
  change (1 + squareSum (periodicFrequency L k) + squareSum (periodicFrequency L k)) ^ (-5 : ℝ) ≤ _
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_right h) (by norm_num)

private theorem torusDiagonalH5Coord_energy (L : ℝ) (f : Grid 4 → ℂ) {B : ℝ}
    (hB : ∀ k, ‖f k‖ ≤ B) :
    (∑' kl : Grid 4 × Grid 4, ENNReal.ofReal (‖torusDiagonalH5Coord L f kl‖ ^ 2)) ≤
      ENNReal.ofReal (B ^ 2) *
        (∑' k : Grid 4, ENNReal.ofReal ((1 + squareSum (periodicFrequency L k)) ^ (-5 : ℝ))) := by
  rw [ENNReal.tsum_prod']
  have he (k : Grid 4) :
      (∑' l : Grid 4, ENNReal.ofReal (‖torusDiagonalH5Coord L f (k, l)‖ ^ 2)) =
        ENNReal.ofReal (torusOperatorH5Weight L k k * ‖f k‖ ^ 2) := by
    rw [tsum_eq_single k]
    · rw [torusDiagonalH5Coord, if_pos rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (torusDiagonalH5Weight_nonneg _ _)]
    · intro l hl
      simp [torusDiagonalH5Coord, Ne.symm hl]
  simp_rw [he]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [← ENNReal.ofReal_mul (sq_nonneg B), mul_comm (B ^ 2)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (torusDiagonalH5Weight_le L k)
    (pow_le_pow_left₀ (norm_nonneg _) (hB k) 2) (sq_nonneg _)
    (Real.rpow_nonneg (by have := squareSum_nonneg (periodicFrequency L k); positivity) _))

theorem torusDiagonalH5Coord_uniform_energy :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (f : Grid 4 → ℂ) (B : ℝ), 0 ≤ B → (∀ k, ‖f k‖ ≤ B) →
        (∑' kl : Grid 4 × Grid 4, ENNReal.ofReal (‖torusDiagonalH5Coord L f kl‖ ^ 2)) ≤
          C * ENNReal.ofReal (L ^ 4 * B ^ 2) := by
  obtain ⟨C, hC, hgrid⟩ := normalized_period_lattice (n := 4) (s := 10) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro L hL f B hB₀ hB
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hsum : ENNReal.ofReal (L⁻¹ ^ (4 : ℕ)) *
      (∑' l : Grid 4, ENNReal.ofReal ((1 + squareSum (periodicFrequency L l)) ^ (-5 : ℝ))) ≤ C := by
    simpa only [Pi.zero_apply, sub_zero, periodicFrequency, squareSum,
      show (-(10 : ℝ) / 2) = -5 by norm_num] using hgrid L hL (0 : Coordinates 4)
  have hscale : ENNReal.ofReal (L ^ (4 : ℕ)) * ENNReal.ofReal (L⁻¹ ^ (4 : ℕ)) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hL₀.le _), ← mul_pow, mul_inv_cancel₀ hL₀.ne', one_pow,
      ENNReal.ofReal_one]
  have hscaled := mul_le_mul_left' hsum (ENNReal.ofReal (L ^ (4 : ℕ)))
  rw [← mul_assoc, hscale, one_mul] at hscaled
  refine (torusDiagonalH5Coord_energy L f hB).trans ?_
  rw [ENNReal.ofReal_mul (pow_nonneg hL₀.le _)]
  exact (mul_le_mul' le_rfl hscaled).trans_eq (by simp only [mul_assoc, mul_comm, mul_left_comm])

private theorem torusDiagonalH5Coord_memℓp {L : ℝ} (hL : 1 ≤ L) (f : Grid 4 → ℂ)
    (B : ℝ) (hB₀ : 0 ≤ B) (hB : ∀ k, ‖f k‖ ≤ B) :
    Memℓp (torusDiagonalH5Coord L f) 2 := by
  obtain ⟨C, hC, h⟩ := torusDiagonalH5Coord_uniform_energy
  have hs := ENNReal.summable_toReal ((h L hL f B hB₀ hB).trans_lt
    (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)).ne
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat, Real.rpow_two] using hs

/-- The spatial (H^{-5}) kernel associated with a bounded diagonal
symbol. -/
def torusDiagonalH5 (L : ℝ) (hL : 1 ≤ L) (f : Grid 4 → ℂ) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ k, ‖f k‖ ≤ B) : TorusOperatorH5 :=
  ⟨torusDiagonalH5Coord L f, torusDiagonalH5Coord_memℓp hL f B hB₀ hB⟩

theorem torusDiagonalH5_apply (L : ℝ) (hL : 1 ≤ L) (f : Grid 4 → ℂ) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ k, ‖f k‖ ≤ B) (kl : Grid 4 × Grid 4) :
    torusDiagonalH5 L hL f hB₀ hB kl = torusDiagonalH5Coord L f kl := rfl

theorem torusDiagonalH5_norm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (f : Grid 4 → ℂ) (B : ℝ)
      (hB₀ : 0 ≤ B) (hB : ∀ k, ‖f k‖ ≤ B),
      ‖torusDiagonalH5 L hL f hB₀ hB‖ ≤ C * L ^ 2 * B := by
  obtain ⟨C, hC, h⟩ := torusDiagonalH5Coord_uniform_energy
  refine ⟨Real.sqrt C.toReal, Real.sqrt_nonneg _, ?_⟩
  intro L hL f B hB₀ hB
  let F := torusDiagonalH5 L hL f hB₀ hB
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Summable (fun kl ↦ ‖F kl‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff hp).mp (lp.memℓp F)
  have hn : ‖F‖ ^ 2 = ∑' kl, ‖F kl‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp F
  have he := h L hL f B hB₀ hB
  change (∑' kl, ENNReal.ofReal (‖F kl‖ ^ 2)) ≤ _ at he
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, ← hn] at he
  have hsq := ENNReal.toReal_mono (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top).ne he
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hsq
  change ‖F‖ ≤ _
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul ENNReal.toReal_nonneg, show L ^ 4 = (L ^ 2) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hB₀, mul_assoc]

/-- Exact nonlinear-versus-affine Green symbol on the torus. -/
def torusMassCoordinateDiffSymbol (L : ℝ) (m m₀ : ℂ) (k : Grid 4) : ℂ :=
  (m + (squareSum (periodicFrequency L k) : ℂ))⁻¹ -
    (m₀ + (squareSum (periodicFrequency L k) : ℂ))⁻¹

theorem torusMassCoordinateDiffSymbol_bound (L : ℝ) {m m₀ : ℂ} {τ D : ℝ} (hD : 0 ≤ D)
    (hm : ‖m - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2)
    (hm₀ : ‖m₀ - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2)
    (hMass : ‖m - m₀‖ ≤ D * angularTimeBracket τ ^ 2) (k : Grid 4) :
    ‖torusMassCoordinateDiffSymbol L m m₀ k‖ ≤ 4 * D :=
  parabolicMassCoordinate_multiplier_error (squareSum_nonneg _) hD hm hm₀ hMass

/-- Uniform-in-frequency spatial (H^{-5}) comparison of the actual
diagonal Green symbols at the nonlinear and affine mass coordinates. -/
theorem torusMassCoordinateDiffH5_norm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (m m₀ : ℂ) (τ D : ℝ)
      (hD : 0 ≤ D)
      (hm : ‖m - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2)
      (hm₀ : ‖m₀ - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2)
      (hMass : ‖m - m₀‖ ≤ D * angularTimeBracket τ ^ 2),
      ‖torusDiagonalH5 L hL (torusMassCoordinateDiffSymbol L m m₀)
        (mul_nonneg (by norm_num) hD) (torusMassCoordinateDiffSymbol_bound L hD hm hm₀ hMass)‖ ≤
        C * L ^ 2 * D := by
  obtain ⟨C, hC, h⟩ := torusDiagonalH5_norm_le
  refine ⟨4 * C, by positivity, ?_⟩
  intro L hL m m₀ τ D hD hm hm₀ hMass
  refine (h L hL _ (4 * D) _ _).trans_eq ?_
  ring

/-- The angular convolution of the temporal cutoff transform with the
diagonal mass-coordinate error. -/
def torusLocalizedMassSymbol (L : ℝ) (a : ℝ → ℂ) (m m₀ : ℝ → ℂ) (σ : ℝ) (k : Grid 4) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℂ) * ∫ τ, a (σ - τ) * torusMassCoordinateDiffSymbol L (m τ) (m₀ τ) k

theorem torusLocalizedMassSymbol_norm_le (L : ℝ) {a m m₀ : ℝ → ℂ} {B : ℝ}
    (ha : Integrable a) (_hB₀ : 0 ≤ B)
    (hB : ∀ τ k, ‖torusMassCoordinateDiffSymbol L (m τ) (m₀ τ) k‖ ≤ B) (σ : ℝ) (k : Grid 4) :
    ‖torusLocalizedMassSymbol L a m m₀ σ k‖ ≤ (2 * Real.pi)⁻¹ * ((∫ τ, ‖a τ‖) * B) := by
  have hi : Integrable (fun τ ↦ ‖a (σ - τ)‖) :=
    (integrable_comp_sub_left (fun τ ↦ ‖a τ‖) σ).mpr ha.norm
  have hn := norm_integral_le_of_norm_le
    (f := fun τ ↦ a (σ - τ) * torusMassCoordinateDiffSymbol L (m τ) (m₀ τ) k)
    (hi.mul_const B) (Eventually.of_forall fun τ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB τ k) (norm_nonneg _))
  rw [integral_mul_const, integral_sub_left_eq_self (fun τ : ℝ ↦ ‖a τ‖) volume σ] at hn
  have hcast : ((2 : ℂ) * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by norm_cast
  rw [torusLocalizedMassSymbol, norm_mul, hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

private def torusMassTimeDecay (σ : ℝ) : ℝ := (1 + σ ^ 2) ^ (-2 : ℝ)

private theorem torusMassTimeDecay_nonneg (σ : ℝ) : 0 ≤ torusMassTimeDecay σ :=
  Real.rpow_nonneg (by positivity) _

private theorem torusMassTimeDecay_integrable : Integrable torusMassTimeDecay := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) (r := 4) (by norm_num)
  simpa only [torusMassTimeDecay, Real.norm_eq_abs, sq_abs, show (-(4 : ℝ) / 2) = -2 by norm_num] using h

private def torusLocalizedMassH7Weight (L : ℝ) (z : TorusResidualFrequency) : ℝ :=
  (1 + squareSum (periodicFrequency L z.2.1) +
    squareSum (periodicFrequency L z.2.2) + z.1 ^ 2) ^ (-7 : ℝ)

private theorem torusLocalizedMassH7Weight_nonneg (L : ℝ) (z : TorusResidualFrequency) :
    0 ≤ torusLocalizedMassH7Weight L z := by
  have h₁ := squareSum_nonneg (periodicFrequency L z.2.1)
  have h₂ := squareSum_nonneg (periodicFrequency L z.2.2)
  exact Real.rpow_nonneg (by positivity) _

private theorem torusLocalizedMassH7Weight_le (L : ℝ) (z : TorusResidualFrequency) :
    torusLocalizedMassH7Weight L z ≤ torusMassTimeDecay z.1 *
      torusOperatorH5Weight L z.2.1 z.2.2 := by
  let b := 1 + squareSum (periodicFrequency L z.2.1) +
    squareSum (periodicFrequency L z.2.2)
  have hb : 1 ≤ b := by
    dsimp [b]
    linarith [squareSum_nonneg (periodicFrequency L z.2.1), squareSum_nonneg (periodicFrequency L z.2.2)]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hs : 0 < b + z.1 ^ 2 := by positivity
  change (b + z.1 ^ 2) ^ (-7 : ℝ) ≤ (1 + z.1 ^ 2) ^ (-2 : ℝ) * b ^ (-5 : ℝ)
  rw [show (-7 : ℝ) = -2 + -5 by norm_num, Real.rpow_add hs]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right hb _) (by norm_num))
    (Real.rpow_le_rpow_of_nonpos hb₀ (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num))
    (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (by positivity) _)

/-- Diagonal Fourier realization of the localized nonlinear-affine
centering error in isotropic (H^{-7}). -/
def torusLocalizedMassH7Coord (L : ℝ) (a : ℝ → ℂ) (m m₀ : ℝ → ℂ)
    (z : TorusResidualFrequency) : ℂ :=
  if z.2.1 = z.2.2 then (Real.sqrt (torusLocalizedMassH7Weight L z) : ℂ) *
    torusLocalizedMassSymbol L a m m₀ z.1 z.2.1 else 0

private theorem torusLocalizedMassH7Coord_measurable (L : ℝ) {a m m₀ : ℝ → ℂ}
    (ha : Measurable a) (hm : Measurable m) (hm₀ : Measurable m₀) :
    Measurable (torusLocalizedMassH7Coord L a m m₀) := by
  apply measurable_from_prod_countable
  intro kl
  by_cases hk : kl.1 = kl.2
  · have hs : Measurable (fun σ : ℝ ↦ torusLocalizedMassSymbol L a m m₀ σ kl.1) := by
      have hdiff : Measurable (fun τ ↦ torusMassCoordinateDiffSymbol L (m τ) (m₀ τ) kl.1) :=
        ((hm.add_const _).inv).sub ((hm₀.add_const _).inv)
      have hi : Measurable (fun z : ℝ × ℝ ↦
          a (z.1 - z.2) * torusMassCoordinateDiffSymbol L (m z.2) (m₀ z.2) kl.1) :=
        (ha.comp (measurable_fst.sub measurable_snd)).mul (hdiff.comp measurable_snd)
      exact ((hi.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable).const_mul _
    let b := 1 + squareSum (periodicFrequency L kl.1) + squareSum (periodicFrequency L kl.2)
    have hw : Measurable (fun σ : ℝ ↦ (Real.sqrt (torusLocalizedMassH7Weight L (σ, kl)) : ℂ)) := by
      change Measurable (fun σ : ℝ ↦ (Real.sqrt ((b + σ ^ 2) ^ (-7 : ℝ)) : ℂ))
      fun_prop
    simp only [torusLocalizedMassH7Coord, if_pos hk]
    exact hw.mul hs
  · simpa only [torusLocalizedMassH7Coord, hk, if_false] using
      (measurable_const : Measurable (fun _ : ℝ ↦ (0 : ℂ)))

private theorem torusLocalizedMassH7Coord_sq_le (L : ℝ) (a : ℝ → ℂ) (m m₀ : ℝ → ℂ)
    (z : TorusResidualFrequency) :
    ‖torusLocalizedMassH7Coord L a m m₀ z‖ ^ 2 ≤
      torusMassTimeDecay z.1 * ‖torusDiagonalH5Coord L (torusLocalizedMassSymbol L a m m₀ z.1) z.2‖ ^ 2 := by
  by_cases hz : z.2.1 = z.2.2
  · simp only [torusLocalizedMassH7Coord, torusDiagonalH5Coord, hz, if_pos,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    rw [Real.sq_sqrt (torusLocalizedMassH7Weight_nonneg _ _),
      Real.sq_sqrt (torusDiagonalH5Weight_nonneg _ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [hz] using torusLocalizedMassH7Weight_le L z)
      (sq_nonneg _)
  · simp [torusLocalizedMassH7Coord, torusDiagonalH5Coord, hz]

/-- Actual isotropic Fourier energy after time localization. A bound
uniform on the inversion line is enough because the cutoff convolution
uses the integrable angular Fourier transform of the time multiplier. -/
theorem torusLocalizedMassH7_uniform_energy :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (a m m₀ : ℝ → ℂ) (B : ℝ), Measurable a → Integrable a → Measurable m → Measurable m₀ →
      0 ≤ B → (∀ τ k, ‖torusMassCoordinateDiffSymbol L (m τ) (m₀ τ) k‖ ≤ B) →
      (∫⁻ z, ENNReal.ofReal (‖torusLocalizedMassH7Coord L a m m₀ z‖ ^ 2) ∂torusResidualFrequencyMeasure) ≤
        C * ENNReal.ofReal (L ^ 4 * (B * ∫ τ, ‖a τ‖) ^ 2) := by
  obtain ⟨C, hC, hSpatial⟩ := torusDiagonalH5Coord_uniform_energy
  let c := (2 * Real.pi)⁻¹
  let M := ENNReal.ofReal (∫ σ, torusMassTimeDecay σ)
  refine ⟨M * C * ENNReal.ofReal (c ^ 2),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC) ENNReal.ofReal_lt_top, ?_⟩
  intro L hL a m m₀ B ha hia hm hm₀ hB₀ hB
  let b := c * ((∫ τ, ‖a τ‖) * B)
  have hb₀ : 0 ≤ b :=
    mul_nonneg (by dsimp [c]; positivity) (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hB₀)
  have hb (σ : ℝ) (k : Grid 4) : ‖torusLocalizedMassSymbol L a m m₀ σ k‖ ≤ b :=
    torusLocalizedMassSymbol_norm_le L hia hB₀ hB σ k
  have hme := ((torusLocalizedMassH7Coord_measurable L ha hm hm₀).norm.pow_const 2).ennreal_ofReal
  have ht : Measurable (fun σ ↦ ENNReal.ofReal (torusMassTimeDecay σ)) := by
    unfold torusMassTimeDecay
    fun_prop
  unfold torusResidualFrequencyMeasure
  rw [lintegral_prod _ hme.aemeasurable]
  calc
    _ ≤ ∫⁻ σ, ENNReal.ofReal (torusMassTimeDecay σ) * (C * ENNReal.ofReal (L ^ 4 * b ^ 2)) := by
      apply lintegral_mono
      intro σ
      change (∫⁻ kl : Grid 4 × Grid 4,
        ENNReal.ofReal (‖torusLocalizedMassH7Coord L a m m₀ (σ, kl)‖ ^ 2) ∂Measure.count) ≤ _
      rw [lintegral_count]
      calc
        _ ≤ ∑' kl : Grid 4 × Grid 4, ENNReal.ofReal (torusMassTimeDecay σ) *
            ENNReal.ofReal (‖torusDiagonalH5Coord L (torusLocalizedMassSymbol L a m m₀ σ) kl‖ ^ 2) := by
          apply ENNReal.tsum_le_tsum
          intro kl
          rw [← ENNReal.ofReal_mul (torusMassTimeDecay_nonneg σ)]
          exact ENNReal.ofReal_le_ofReal (torusLocalizedMassH7Coord_sq_le L a m m₀ (σ, kl))
        _ ≤ _ := by
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul' le_rfl (hSpatial L hL _ b hb₀ (hb σ))
    _ = _ := by
      rw [lintegral_mul_const _ ht, ← ofReal_integral_eq_lintegral_ofReal torusMassTimeDecay_integrable
        (Eventually.of_forall torusMassTimeDecay_nonneg)]
      change M * (C * ENNReal.ofReal (L ^ 4 * b ^ 2)) = _
      have he : L ^ 4 * b ^ 2 = c ^ 2 * (L ^ 4 * (B * ∫ τ, ‖a τ‖) ^ 2) := by
        dsimp [b]; ring
      rw [he, ENNReal.ofReal_mul (sq_nonneg c)]
      simp only [mul_assoc]

/-- A compact (C^2) temporal multiplier has integrable angular Fourier
transform. This supplies the time cutoff in the uniform-line estimate. -/
theorem angularFourier_integrable_of_c2_cutoff {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) : Integrable (angularFourier ψ) := by
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ₁' : ContDiff ℝ 1 (deriv ψ) := by
    have hf : ContDiff ℝ 1 (fderiv ℝ ψ) :=
      (contDiff_succ_iff_fderiv (n := 1)).1 hψ |>.2.2
    simpa only [deriv_fderiv] using hf.clm_apply (contDiff_const (c := (1 : ℝ)))
  obtain ⟨A, hA₀, hi, hme, hA⟩ := angularFourier_timeCutoff_bound hψ₁ hs
  obtain ⟨D, hD₀, hid, _, hD⟩ := angularFourier_timeCutoff_bound hψ₁' hs.deriv
  have hder (τ : ℝ) : angularFourier (deriv ψ) τ =
      (τ : ℂ) * Complex.I * angularFourier ψ τ := by
    have h := congrFun (Real.fourierIntegral_deriv hi (hψ.differentiable (by norm_num)) hid)
      (τ / (2 * Real.pi))
    unfold angularFourier
    rw [h, smul_eq_mul]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  refine (integrable_inv_one_add_sq.const_mul (A + D)).mono' hme.aestronglyMeasurable ?_
  filter_upwards with τ
  change ‖angularFourier ψ τ‖ ≤ (A + D) * (1 + τ ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hA' : ‖angularFourier ψ τ‖ ≤ A :=
    (le_mul_of_one_le_left (norm_nonneg _) (angularTimeBracket_one_le τ)).trans (hA τ)
  have hb : |τ| ≤ angularTimeBracket τ := by
    unfold angularTimeBracket
    rw [← Real.sqrt_sq_eq_abs τ]
    exact Real.sqrt_le_sqrt (by linarith)
  have hD' : τ ^ 2 * ‖angularFourier ψ τ‖ ≤ D := by
    have h := hD τ
    simp only [hder, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    rw [← sq_abs τ, pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb (mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans h
  rw [mul_comm, add_mul, one_mul]
  exact add_le_add hA' hD'

/-- In the actual parabolic centering comparison the cutoff is multiplied
by (e^t) before taking its angular Fourier transform. -/
theorem angularFourier_laplaceTimeCutoff_integrable {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ 2 χ) (hs : HasCompactSupport χ) :
    Integrable (angularFourier (fun t : ℝ ↦ χ t * Complex.exp (t : ℂ))) := by
  have hexp : ContDiff ℝ 2 (fun t : ℝ ↦ Complex.exp (t : ℂ)) :=
    Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff
  exact angularFourier_integrable_of_c2_cutoff (hχ.mul hexp) hs.mul_right

/-- Deterministic centering of the actual free term in the finite
parametrix. For derivative error (K), the squared Fourier
(H^{-7}) cost of replacing the nonlinear mass by the affine heat center
is (O_chi(L^4 K^2)). The spatial factor is kept explicit. -/
theorem torusLocalizedNonlinearMassH7_energy :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (χ : ℝ → ℂ) (_ : ContDiff ℝ 2 χ) (_ : HasCompactSupport χ)
        (D : ℂ → ℂ) (m : ℝ → ℂ) (β η K : ℝ),
        Measurable m → (1 / 2 : ℝ) ≤ β → |β - 1| ≤ (1 / 4 : ℝ) → η ≤ 1 / 2 → 0 ≤ K →
        (∀ τ, ‖m τ - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2) →
        (∀ τ, m τ + D (m τ) = 1 + parabolicLaplaceLine τ + D 1) →
        (∀ τ, ‖D (m τ) - D (parabolicAffineMass β τ)‖ ≤ η * ‖m τ - parabolicAffineMass β τ‖) →
        (∀ u : ℂ, 1 ≤ u.re → DifferentiableAt ℂ D u) →
        (∀ u : ℂ, 1 ≤ u.re → ‖1 + deriv D u - (β : ℂ)‖ ≤ K * (1 + ‖u‖)) →
        let a := angularFourier (fun t : ℝ ↦ χ t * Complex.exp (t : ℂ))
        (∫⁻ z, ENNReal.ofReal
          (‖torusLocalizedMassH7Coord L a m (parabolicAffineMass β) z‖ ^ 2)
            ∂torusResidualFrequencyMeasure) ≤
          C * ENNReal.ofReal (L ^ 4 * (K * ∫ τ, ‖a τ‖) ^ 2) := by
  obtain ⟨C, hC, h⟩ := torusLocalizedMassH7_uniform_energy
  refine ⟨C * ENNReal.ofReal (64 ^ 2), ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top, ?_⟩
  intro L hL χ hχ hs D m β η K hm hβ hβclose hη hK hball hroot hLip hdiff hRate
  let a := angularFourier (fun t : ℝ ↦ χ t * Complex.exp (t : ℂ))
  have ha : Integrable a := angularFourier_laplaceTimeCutoff_integrable hχ hs
  obtain ⟨_, _, _, ham, _⟩ := angularFourier_laplaceTimeCutoff_bound (hχ.of_le (by norm_num)) hs
  have hm₀ : Measurable (parabolicAffineMass β) := by unfold parabolicAffineMass parabolicLaplaceLine; fun_prop
  have hh (τ : ℝ) (k : Grid 4) :
      ‖torusMassCoordinateDiffSymbol L (m τ) (parabolicAffineMass β τ) k‖ ≤ 64 * K := by
    rw [show (64 : ℝ) * K = 4 * (16 * K) by ring]
    exact torusMassCoordinateDiffSymbol_bound L (by positivity) (hball τ)
      (parabolicAffineMass_in_line_ball hβ hβclose)
      (parabolicMassCoordinate_line_error hβ hη hK (hroot τ) (hLip τ) hdiff hRate) k
  refine (h L hL a m (parabolicAffineMass β) (64 * K) ham.measurable ha hm hm₀ (by positivity) hh).trans_eq ?_
  change C * ENNReal.ofReal (L ^ 4 * ((64 * K) * ∫ τ, ‖a τ‖) ^ 2) = _
  rw [show L ^ 4 * ((64 * K) * ∫ τ, ‖a τ‖) ^ 2 =
    64 ^ 2 * (L ^ 4 * (K * ∫ τ, ‖a τ‖) ^ 2) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64 ^ 2), ← mul_assoc]

end PAM4D
