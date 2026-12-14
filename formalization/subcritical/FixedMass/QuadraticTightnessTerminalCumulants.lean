import FixedMass.QuadraticTightnessTerminalApproximation
import PAM4D.StochasticGaussianBlocks
import PAM4D.StochasticWard

/-!
# Literal scalar and mixed cumulants at the terminal scale

A tested covariance is a sum of the effective self covariance, the
white-noise covariance, and twice their mixed covariance. Higher
cumulants expand into the actual stochastic slots. The expansion only
uses the finite moments of the two scalar observations.
-/

open Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace FixedMass
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem whiteNoise_terminalMean_eq_zero {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (W : WhiteNoiseLaw ν P) (h : Lp ℝ 2 ν) :
    (∫ ω, W.evaluate h ω ∂P) = 0 := by
  have hW := W.integral_Wick (fun _ : Fin 1 => h) {0}
  simpa [uvRealWickSum] using hW

theorem whiteNoise_terminal_memLp_two {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (W : WhiteNoiseLaw ν P) (h : Lp ℝ 2 ν) : MemLp (W.evaluate h) 2 P := by
  apply (memLp_two_iff_integrable_sq (W.measurable_evaluate h).aestronglyMeasurable).2
  simpa only [Nat.mul_one, sq_abs] using W.integrable_even_abs h 1

theorem whiteNoise_terminal_abs_moment_integrable [IsFiniteMeasure P]
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (W : WhiteNoiseLaw ν P) (h : Lp ℝ 2 ν) (k : ℕ) :
    Integrable (fun ω ↦ |W.evaluate h ω| ^ k) P := by
  have hEven := W.integrable_even_abs h k
  have hOne : Integrable (fun ω ↦ 1 + |W.evaluate h ω| ^ (2 * k)) P :=
    (integrable_const (1 : ℝ)).add hEven
  apply hOne.mono' (((W.measurable_evaluate h).abs.pow_const k).aestronglyMeasurable)
  exact ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), mul_comm 2 k, pow_mul]
    nlinarith only [sq_nonneg (|W.evaluate h ω| ^ k - 1)]

/-- Quantitative Gaussian moment bound for any fixed localized
noise test. The square-root growth is retained in the moment order. -/
theorem whiteNoise_terminal_even_abs_moment_le
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (W : WhiteNoiseLaw ν P) (h : Lp ℝ 2 ν) (n : ℕ) :
    (∫ ω, |W.evaluate h ω| ^ (2 * n) ∂P) ≤
      (Real.sqrt (2 * n) * ‖h‖) ^ (2 * n) := by
  have hCount : uvPairingCount n ≤ (2 * n) ^ n := calc
    _ ≤ 2 ^ n * n.factorial := uvPairingCount_factorial n
    _ ≤ 2 ^ n * n ^ n := Nat.mul_le_mul_left _ (Nat.factorial_le_pow n)
    _ = _ := (mul_pow ..).symm
  rw [W.integral_even_abs, real_inner_self_eq_norm_sq, mul_pow, pow_mul (Real.sqrt (2 * n)),
    Real.sq_sqrt (by positivity)]
  have hCountR : (uvPairingCount n : ℝ) ≤ (2 * (n : ℝ)) ^ n := by exact_mod_cast hCount
  rw [← pow_mul ‖h‖ 2 n]
  exact mul_le_mul_of_nonneg_right hCountR (by positivity)

theorem realTestedCumulant_whiteNoise_add_one [IsFiniteMeasure P]
    {X : Type*} [MeasurableSpace X] {ν : Measure X} (W : WhiteNoiseLaw ν P) (h : Lp ℝ 2 ν)
    {Y : Ω → ℝ} (hY : Integrable Y P) :
    realTestedCumulant P (fun ω ↦ W.evaluate h ω + Y ω) 1 = ∫ ω, Y ω ∂P := by
  rw [realTestedCumulant_one, integral_add
    (MemLp.integrable (by norm_num) (whiteNoise_terminal_memLp_two W h)) hY,
    whiteNoise_terminalMean_eq_zero, zero_add]

/-- Exact covariance decomposition for a test of the original white noise
and an arbitrary square-integrable effective observation on the same space. -/
theorem realTestedCumulant_whiteNoise_add_two [IsFiniteMeasure P]
    {X : Type*} [MeasurableSpace X] {ν : Measure X} (W : WhiteNoiseLaw ν P) (h : Lp ℝ 2 ν)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    realTestedCumulant P (fun ω ↦ W.evaluate h ω + Y ω) 2 =
      ‖h‖ ^ 2 + 2 * (∫ ω, W.evaluate h ω * Y ω ∂P) + realTestedCumulant P Y 2 := by
  have hW := whiteNoise_terminal_memLp_two W h
  have hiW := MemLp.integrable (by norm_num) hW
  have hiY := MemLp.integrable (by norm_num) hY
  have hiProduct : Integrable (fun ω ↦ W.evaluate h ω * Y ω) P := hW.integrable_mul hY
  have hiSquare : (∫ ω, W.evaluate h ω ^ 2 ∂P) = ‖h‖ ^ 2 := by
    simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using W.integral_noise_product h h
  rw [realTestedCumulant_two, realTestedCumulant_two, integral_add hiW hiY,
    whiteNoise_terminalMean_eq_zero, zero_add]
  simp_rw [add_sq, mul_assoc]
  have hA := integral_add (hW.integrable_sq.add (hiProduct.const_mul 2)) hY.integrable_sq
  have hB := integral_add hW.integrable_sq (hiProduct.const_mul 2)
  simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply] at hA hB
  rw [hA, hB, integral_const_mul, hiSquare]
  ring

theorem tendsto_realTestedCumulant_whiteNoise_add_one [IsFiniteMeasure P]
    {X : Type*} [MeasurableSpace X] {ν : Measure X} (W : WhiteNoiseLaw ν P) (h : Lp ℝ 2 ν)
    {l : Filter ι} (Y : ι → Ω → ℝ) (hY : ∀ i, Integrable (Y i) P)
    (hMean : Tendsto (fun i ↦ ∫ ω, Y i ω ∂P) l (𝓝 0)) :
    Tendsto (fun i ↦ realTestedCumulant P (fun ω ↦ W.evaluate h ω + Y i ω) 1) l (𝓝 0) :=
  hMean.congr (fun i ↦ (realTestedCumulant_whiteNoise_add_one W h (hY i)).symm)

/-- The two RG covariance coefficients and the tested localization errors
give the mixed limiting variance via the literal second cumulant. -/
theorem tendsto_realTestedCumulant_whiteNoise_add_two [IsFiniteMeasure P]
    {X : Type*} [MeasurableSpace X] {ν : Measure X} (W : WhiteNoiseLaw ν P) (h q : Lp ℝ 2 ν)
    {l : Filter ι} {strength : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (Y : ι → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 P)
    {self cross selfError crossError : ι → ℝ}
    (hSelf : Tendsto self l (𝓝 (varianceFlow strength 1 / strength ^ 2)))
    (hCross : Tendsto cross l (𝓝 (responseFlow strength 1)))
    (hSelfError : Tendsto selfError l (𝓝 0)) (hCrossError : Tendsto crossError l (𝓝 0))
    (hSelfCov : ∀ᶠ i in l, realTestedCumulant P (Y i) 2 = self i * ‖q‖ ^ 2 + selfError i)
    (hCrossCov : ∀ᶠ i in l, (∫ ω, W.evaluate h ω * Y i ω ∂P) =
      cross i * ⟪h, q⟫_ℝ + crossError i) :
    Tendsto (fun i ↦ realTestedCumulant P (fun ω ↦ W.evaluate h ω + Y i ω) 2) l
      (𝓝 (jointVariance (beta strength) h q)) := by
  have hError : Tendsto (fun i ↦ selfError i + 2 * crossError i) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hSelfError.add (hCrossError.const_mul 2)
  refine tendsto_joint_second_cumulant hstrength hcrit h q hSelf hCross hError ?_
  filter_upwards [hSelfCov, hCrossCov] with i hiSelf hiCross
  rw [realTestedCumulant_whiteNoise_add_two W h (hY i), hiSelf, hiCross]
  ring

/-- Each mixed block product is integrable once the slot variables have
their ordinary absolute moments. The only estimate used is the maximum of
the finitely many absolute factors. -/
theorem integrable_prod_real_cast_of_moments [IsFiniteMeasure P]
    {J : Type*} [Fintype J] (Y : J → Ω → ℝ)
    (hY : ∀ j, Measurable (Y j))
    (hMom : ∀ j k : _, Integrable (fun ω ↦ |Y j ω| ^ k) P) :
    Integrable (fun ω ↦ ∏ j : J, (Y j ω : ℂ)) P := by
  classical
  rcases isEmpty_or_nonempty J with hEmpty | hJ
  · simp [integrable_const]
  have hSum : Integrable (fun ω ↦ ∑ j : J, |Y j ω| ^ Fintype.card J) P :=
    integrable_finset_sum _ (fun j _ ↦ hMom j _)
  have hProd : Measurable (fun ω ↦ ∏ j : J, (Y j ω : ℂ)) :=
    Finset.measurable_prod _ fun j _ ↦ Complex.continuous_ofReal.measurable.comp (hY j)
  apply hSum.mono' hProd.aestronglyMeasurable
  exact ae_of_all _ fun ω ↦ by
    obtain ⟨j, hj, hjMax⟩ := Finset.exists_max_image (Finset.univ : Finset J)
      (fun j ↦ |Y j ω|) Finset.univ_nonempty
    rw [norm_prod]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ∏ _i : J, |Y j ω| := Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _)
        (fun i hi ↦ hjMax i hi)
      _ = |Y j ω| ^ Fintype.card J := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun i : J ↦ |Y i ω| ^ Fintype.card J)
        (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) hj

def terminalCumulantChoice (Y Z : Ω → ℝ) : Fin 2 → Ω → ℝ := ![Y, Z]

/-- Exact mixed-slot expansion for every order of a literal tested sum. -/
theorem realTestedCumulant_terminal_sum_eq [IsFiniteMeasure P] (Y Z : Ω → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z)
    (hYMom : ∀ k : ℕ, Integrable (fun ω ↦ |Y ω| ^ k) P)
    (hZMom : ∀ k : ℕ, Integrable (fun ω ↦ |Z ω| ^ k) P) (k : ℕ) :
    (realTestedCumulant P (fun ω ↦ Y ω + Z ω) k : ℂ) =
      ∑ a : Fin k → Fin 2, uvOrderedCumulant P (fun j ω ↦ (terminalCumulantChoice Y Z (a j) ω : ℂ)) := by
  classical
  rw [realTestedCumulant_ofReal]
  have hI (a : Fin k → Fin 2) (p : Setoid (Fin k)) (b : Quotient p) :
      Integrable (fun ω ↦ ∏ j : UVDependentBlock p b, (terminalCumulantChoice Y Z (a j.1) ω : ℂ)) P := by
    apply integrable_prod_real_cast_of_moments
    · intro j
      generalize hSide : a j.1 = side
      fin_cases side <;> first | exact hY | exact hZ
    · intro j q
      generalize hSide : a j.1 = side
      fin_cases side <;> first | exact hYMom q | exact hZMom q
  have hEq : (fun (_ : Fin k) ω ↦ ((Y ω + Z ω : ℝ) : ℂ)) =
      fun (_ : Fin k) ω ↦ ∑ s : Fin 2, (terminalCumulantChoice Y Z s ω : ℂ) := by
    funext j ω
    simp [Fin.sum_univ_two, terminalCumulantChoice, Complex.ofReal_add]
  rw [hEq]
  convert uvOrderedCumulant_sum_choices (P := P)
    (fun (_ : Fin k) (s : Fin 2) ω ↦ (terminalCumulantChoice Y Z s ω : ℂ)) hI using 2
  ext a
  simp

/-- The mixture has each tested moment if both scalar components do. -/
theorem integrable_terminal_sum_pow {Y Z : Ω → ℝ} (hY : Measurable Y) (hZ : Measurable Z)
    {k : ℕ} (hYMom : Integrable (fun ω ↦ |Y ω| ^ k) P)
    (hZMom : Integrable (fun ω ↦ |Z ω| ^ k) P) :
    Integrable (fun ω ↦ (Y ω + Z ω) ^ k) P := by
  apply ((hYMom.add hZMom).const_mul ((2 : ℝ) ^ k)).mono'
    (((hY.add hZ).pow_const k).aestronglyMeasurable)
  exact ae_of_all _ fun ω ↦ by
    let b := max |Y ω| |Z ω|
    have hb : 0 ≤ b := (abs_nonneg (Y ω)).trans (le_max_left _ _)
    have hAdd : |Y ω + Z ω| ≤ 2 * b := calc
      _ ≤ |Y ω| + |Z ω| := abs_add_le ..
      _ ≤ b + b := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = _ := (two_mul b).symm
    have hB : b ^ k ≤ |Y ω| ^ k + |Z ω| ^ k := by
      rcases le_total |Y ω| |Z ω| with h | h
      · dsimp only [b]
        rw [max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      · dsimp only [b]
        rw [max_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs, abs_pow]
    calc
      _ ≤ (2 * b) ^ k := pow_le_pow_left₀ (abs_nonneg _) hAdd _
      _ = (2 : ℝ) ^ k * b ^ k := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

/-- Quantitative passage from the mixed slots to the tested sum. -/
theorem abs_realTestedCumulant_terminal_sum_le [IsFiniteMeasure P] (Y Z : Ω → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z)
    (hYMom : ∀ k : ℕ, Integrable (fun ω ↦ |Y ω| ^ k) P)
    (hZMom : ∀ k : ℕ, Integrable (fun ω ↦ |Z ω| ^ k) P) (k : ℕ) {C : ℝ}
    (hSlot : ∀ a : Fin k → Fin 2,
      ‖uvOrderedCumulant P (fun j ω ↦ (terminalCumulantChoice Y Z (a j) ω : ℂ))‖ ≤ C) :
    |realTestedCumulant P (fun ω ↦ Y ω + Z ω) k| ≤ (2 : ℝ) ^ k * C := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    realTestedCumulant_terminal_sum_eq Y Z hY hZ hYMom hZMom k]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ hSlot a).trans_eq ?_)
  simp [Fintype.card_pi, nsmul_eq_mul]

/-- A vanishing common bound on the actual mixed slot cumulants gives the
vanishing higher cumulant of the tested terminal observation. -/
theorem tendsto_realTestedCumulant_terminal_sum_of_slots [IsFiniteMeasure P]
    {l : Filter ι} (Y : ι → Ω → ℝ) (Z : Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hZ : Measurable Z)
    (hYMom : ∀ i (k : ℕ), Integrable (fun ω ↦ |Y i ω| ^ k) P)
    (hZMom : ∀ k : ℕ, Integrable (fun ω ↦ |Z ω| ^ k) P) (k : ℕ)
    {error : ι → ℝ} (hError : Tendsto error l (𝓝 0))
    (hSlot : ∀ᶠ i in l, ∀ a : Fin k → Fin 2,
      ‖uvOrderedCumulant P (fun j ω ↦ (terminalCumulantChoice (Y i) Z (a j) ω : ℂ))‖ ≤ error i) :
    Tendsto (fun i ↦ realTestedCumulant P (fun ω ↦ Y i ω + Z ω) k) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hErr : Tendsto (fun i ↦ (2 : ℝ) ^ k * error i) l (𝓝 0) := by
    simpa only [mul_zero] using hError.const_mul ((2 : ℝ) ^ k)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hErr
  filter_upwards [hSlot] with i hi
  simpa only [Real.norm_eq_abs] using
    abs_realTestedCumulant_terminal_sum_le (Y i) Z (hY i) hZ (hYMom i) hZMom k hi

/-- Dividing each of the actual slots by the coupling cancels its full
power in the bound for the unnormalized mixed cumulant. -/
theorem norm_orderedCumulant_terminal_normalize_le (k : ℕ) {g D : ℝ} (hg : g ≠ 0)
    (Y Z : Ω → ℝ) (a : Fin k → Fin 2)
    (hRaw : ‖uvOrderedCumulant P (fun j ω ↦ (terminalCumulantChoice Y Z (a j) ω : ℂ))‖ ≤
      |g| ^ k * D) :
    ‖uvOrderedCumulant P (fun j ω ↦
      (terminalCumulantChoice (fun ω ↦ g⁻¹ * Y ω) (fun ω ↦ g⁻¹ * Z ω) (a j) ω : ℂ))‖ ≤ D := by
  have hEq : (fun j ω ↦
      (terminalCumulantChoice (fun ω ↦ g⁻¹ * Y ω) (fun ω ↦ g⁻¹ * Z ω) (a j) ω : ℂ)) =
      fun j ω ↦ ((g⁻¹ : ℝ) : ℂ) * (terminalCumulantChoice Y Z (a j) ω : ℂ) := by
    funext j ω
    generalize hSide : a j = side
    fin_cases side <;> simp [terminalCumulantChoice, Complex.ofReal_mul]
  rw [hEq, uvOrderedCumulant_mul_slots (P := P), norm_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  refine (mul_le_mul_of_nonneg_left hRaw (pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _)).trans_eq ?_
  rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr hg)), one_mul]

/-- Every power at least two of the terminal radius absorbs any fixed
logarithmic loss. This covers the mixed-cumulant factor `r^(2k-4)`. -/
theorem tendsto_terminalRadius_log_weight (n d : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun L ↦ (finalRadius L) ^ n * (1 + Real.log L) ^ d) atTop (𝓝 0) := by
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_terminal_log_rate (2 * d))
  simp only [Real.sqrt_zero] at hSqrt
  refine squeeze_zero' ?_ ?_ hSqrt
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hLog := Real.log_nonneg hL
    exact mul_nonneg (pow_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) _) _)
      (pow_nonneg (by linarith) _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    let b := 1 + Real.log L
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hb : 0 ≤ b := add_nonneg zero_le_one (Real.log_nonneg hL)
    have hr : 0 ≤ finalRadius L := Real.rpow_nonneg hL₀ _
    have hr₁ : finalRadius L ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
    have hSq : (finalRadius L) ^ 2 = Real.sqrt (L ^ (-1 / 4 : ℝ)) := by
      rw [finalRadius, ← Real.rpow_mul_natCast hL₀, Real.sqrt_eq_rpow, ← Real.rpow_mul hL₀]
      norm_num
    calc
      _ ≤ (finalRadius L) ^ 2 * b ^ d :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr₁ hn) (pow_nonneg hb _)
      _ = Real.sqrt (L ^ (-1 / 4 : ℝ) * b ^ (2 * d)) := by
        rw [Real.sqrt_mul (Real.rpow_nonneg hL₀ _), hSq, mul_comm 2 d, pow_mul,
          Real.sqrt_sq (pow_nonneg hb _)]

theorem tendsto_terminalHigherCumulant_error (k d : ℕ) (hk : 3 ≤ k) (B : ℝ) :
    Tendsto (fun ε ↦ B * (finalRadius (logCutoff ε)) ^ (2 * k - 4) *
      (1 + Real.log (logCutoff ε)) ^ d) cutoffFilter (𝓝 0) := by
  have hL : Tendsto logCutoff cutoffFilter atTop := by
    have h : Tendsto (fun ε : ℝ ↦ -Real.log ε) cutoffFilter atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact h.congr fun ε ↦ by simp only [logCutoff, one_div, Real.log_inv]
  have h := ((tendsto_terminalRadius_log_weight (2 * k - 4) d (by omega)).comp hL).const_mul B
  simpa only [mul_zero, Function.comp_apply, mul_assoc] using h

/-- Scalar tested RG data before cumulant assembly. The higher estimate is
for the unnormalized effective and original-noise slots and includes the
first moment error from localization in each covariance. -/
structure TerminalScalarRGInput {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (W : WhiteNoiseLaw ν P) (h q : Lp ℝ 2 ν) (strength : ℝ) (Y : ℝ → Ω → ℝ) where
  abs_moment : ∀ ε (k : ℕ), Integrable (fun ω ↦ |Y ε ω| ^ k) P
  mean : Tendsto (fun ε ↦ ∫ ω, Y ε ω ∂P) cutoffFilter (𝓝 0)
  self : ℝ → ℝ
  cross : ℝ → ℝ
  selfError : ℝ → ℝ
  crossError : ℝ → ℝ
  self_limit : Tendsto self cutoffFilter (𝓝 (varianceFlow strength 1 / strength ^ 2))
  cross_limit : Tendsto cross cutoffFilter (𝓝 (responseFlow strength 1))
  selfError_limit : Tendsto selfError cutoffFilter (𝓝 0)
  crossError_limit : Tendsto crossError cutoffFilter (𝓝 0)
  self_covariance : ∀ᶠ ε in cutoffFilter,
    realTestedCumulant P (Y ε) 2 = self ε * ‖q‖ ^ 2 + selfError ε
  mixed_covariance : ∀ᶠ ε in cutoffFilter, (∫ ω, W.evaluate h ω * Y ε ω ∂P) =
    cross ε * ⟪h, q⟫_ℝ + crossError ε
  higher_slots : ∀ k ≥ 3, ∃ (d : ℕ) (B : ℝ), ∀ᶠ ε in cutoffFilter, ∀ a : Fin k → Fin 2,
    let g := coupling strength ε
    ‖uvOrderedCumulant P (fun j ω ↦
      (terminalCumulantChoice (fun ω ↦ g * Y ε ω) (fun ω ↦ g * W.evaluate h ω) (a j) ω : ℂ))‖ ≤
      |g| ^ k * (B * (finalRadius (logCutoff ε)) ^ (2 * k - 4) * (1 + Real.log (logCutoff ε)) ^ d)

theorem TerminalScalarRGInput.higher_tested [IsFiniteMeasure P]
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {W : WhiteNoiseLaw ν P}
    {h q : Lp ℝ 2 ν} {strength : ℝ} {Y : ℝ → Ω → ℝ}
    (data : TerminalScalarRGInput W h q strength Y) (hstrength : 0 < strength)
    (hY : ∀ ε, Measurable (Y ε)) (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun ε ↦ realTestedCumulant P (fun ω ↦ W.evaluate h ω + Y ε ω) k)
      cutoffFilter (𝓝 0) := by
  obtain ⟨d, B, hSlot⟩ := data.higher_slots k hk
  have hErr := tendsto_terminalHigherCumulant_error k d hk B
  have hMixed := tendsto_realTestedCumulant_terminal_sum_of_slots Y (W.evaluate h)
    hY (W.measurable_evaluate h) data.abs_moment
    (whiteNoise_terminal_abs_moment_integrable W h) k hErr (by
      filter_upwards [hSlot, coupling_eventually_pos_real_cutoff hstrength] with ε hε hCoupling a
      have hN := norm_orderedCumulant_terminal_normalize_le (P := P) k hCoupling.ne'
        (fun ω ↦ coupling strength ε * Y ε ω) (fun ω ↦ coupling strength ε * W.evaluate h ω)
        a (hε a)
      simpa only [← mul_assoc, inv_mul_cancel₀ hCoupling.ne', one_mul] using hN)
  simpa only [add_comm (W.evaluate h _)] using hMixed

/-- Convert scalar tested RG estimates and the actual unnormalized mixed
slot estimates into the cumulant inputs of the terminal phase comparison. -/
def PhaseScreeningCumulantInput.ofTerminalScalarRG [IsFiniteMeasure P]
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {W : WhiteNoiseLaw ν P}
    {h q : Lp ℝ 2 ν} {strength : ℝ} {Y effective : ℝ → Ω → ℝ}
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (hY : ∀ ε, Measurable (Y ε))
    (data : TerminalScalarRGInput W h q strength Y)
    (hEffective : ∀ ε ω, effective ε ω = W.evaluate h ω + Y ε ω)
    (original modified : ℝ → ℂ) (error : ℝ → ℝ)
    (hError : Tendsto error cutoffFilter (𝓝 0))
    (hScreen : ∀ᶠ ε in cutoffFilter, ‖original ε - modified ε‖ ≤ error ε) :
    PhaseScreeningCumulantInput P cutoffFilter original modified effective
      (jointVariance (beta strength) h q) := by
  have hObs (ε : ℝ) : effective ε = fun ω ↦ W.evaluate h ω + Y ε ω := funext (hEffective ε)
  have hY₁ (ε : ℝ) : Integrable (Y ε) P := by
    exact (data.abs_moment ε 1).mono' (hY ε).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simp only [pow_one, Real.norm_eq_abs, le_refl])
  have hY₂ (ε : ℝ) : MemLp (Y ε) 2 P :=
    (memLp_two_iff_integrable_sq (hY ε).aestronglyMeasurable).2
      (by simpa only [sq_abs] using data.abs_moment ε 2)
  refine {
    screeningError := error
    screening := hScreen
    screening_rate := hError
    integrable_effective := ?_
    first := ?_
    second := ?_
    higher := ?_ }
  · intro ε k
    rw [hObs ε]
    exact integrable_terminal_sum_pow (W.measurable_evaluate h) (hY ε)
      (whiteNoise_terminal_abs_moment_integrable W h k) (data.abs_moment ε k)
  · simpa only [hObs] using
      tendsto_realTestedCumulant_whiteNoise_add_one W h Y hY₁ data.mean
  · simpa only [hObs] using
      tendsto_realTestedCumulant_whiteNoise_add_two W h q hstrength hcrit Y hY₂
        data.self_limit data.cross_limit data.selfError_limit data.crossError_limit
        data.self_covariance data.mixed_covariance
  · intro k hk
    simpa only [hObs] using data.higher_tested hstrength hY k hk

section PhysicalTerminalCumulants

variable {p : ProbabilityMeasure Ω} {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
variable (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
variable (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))

/-- The kernel-only component of the canonical diagonal phase. -/
def canonicalTerminalDiagonalKernelObservation
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    (f : UnitTorusRapidCoefficientSpace) (ε : ℝ) (ω : Ω) : ℝ :=
  let V := effectivePotential (cutoffGreen m (operator.τ ε) hm (operator.τ_pos ε)) (operator.U ε ω)
  let u := bareGreen m hm (terminalLowProjection (operator.τ ε) (unitTorusRapidPhysicalProbe m hm f).test)
  (coupling strength ε)⁻¹ * (⟪u, V u⟫_ℂ).re

/-- The kernel-only component of the canonical mixed phase. -/
def canonicalTerminalMixedKernelObservation
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (ω : Ω) : ℝ :=
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  let V := effectivePotential (cutoffGreen m (operator.τ ε) hm (operator.τ_pos ε)) (operator.U ε ω)
  let u (i : Fin n) := bareGreen m hm (terminalLowProjection (operator.τ ε) (M.probe i).test)
  (coupling strength ε)⁻¹ * ∑ i : Fin n, t i * (⟪u i, V (u i)⟫_ℂ).re

def canonicalTerminalDiagonalCumulantInput_of_scalar
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    (C : ℝ → ℝ) (f : UnitTorusRapidCoefficientSpace)
    (data : TerminalScalarRGInput W 0 (unitTorusRapidPhysicalProbe m hm f).greenTest strength
      (canonicalTerminalDiagonalKernelObservation (strength := strength) hm operator f))
    (error : ℝ → ℝ)
    (hError : Tendsto error cutoffFilter (𝓝 0))
    (hScreen : ∀ᶠ ε in cutoffFilter,
      ‖canonicalOriginalDiagonalComplexPhase p W φ m hm strength C f ε -
        operator.nonrealPhase (coupling strength) (Finset.univ : Finset (Fin 1))
          (fun _ ↦ (unitTorusRapidPhysicalProbe m hm f).test)
          (diagonalTerminalOffset (strength := strength) hm W f) ε‖ ≤ error ε) :
    canonicalTerminalDiagonalCumulantInput (strength := strength) hm φ W operator C f := by
  letI : IsProbabilityMeasure (p : Measure Ω) := p.2
  let F : Fin 1 → UnitTorusL2 := fun _ ↦ (unitTorusRapidPhysicalProbe m hm f).test
  let off := diagonalTerminalOffset (strength := strength) hm W f
  let E := operator.effectiveObservation (coupling strength) Finset.univ F off
  let Y := canonicalTerminalDiagonalKernelObservation (strength := strength) hm operator f
  have hObs (ε : ℝ) (ω : Ω) : E ε ω = W.evaluate 0 ω + Y ε ω :=
    canonicalTerminalDiagonal_effectiveObservation_eq (strength := strength) hm W operator f ε ω
  have hY (ε : ℝ) : Measurable (Y ε) := by
    have hMeas := operator.measurable_effectiveObservation (coupling strength) Finset.univ F off
      (fun _ ↦ (W.measurable_evaluate 0).add measurable_const) ε
    have hYEq : Y ε = fun ω ↦ E ε ω - W.evaluate 0 ω := by
      funext ω
      rw [hObs]
      abel
    rw [hYEq]
    exact hMeas.sub (W.measurable_evaluate 0)
  exact PhaseScreeningCumulantInput.ofTerminalScalarRG hstrength hcrit hY data hObs _ _ error hError hScreen

def canonicalTerminalMixedCumulantInput_of_scalar
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    (C : ℝ → ℝ) {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (ht : ∀ j, 0 ≤ t j)
    (data : let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
      TerminalScalarRGInput W (M.noiseDirection t) (M.kernelDirection t) strength
        (canonicalTerminalMixedKernelObservation (strength := strength) hm φ W W' hind operator t))
    (error : ℝ → ℝ)
    (hError : Tendsto error cutoffFilter (𝓝 0))
    (hScreen : ∀ᶠ ε in cutoffFilter,
      ‖canonicalOriginalComplexPhase p W W' hind φ m hm strength C t ε -
        operator.nonrealPhase (coupling strength) Finset.univ
          (weightedTerminalTest (strength := strength) hm φ W W' hind t)
          (mixedTerminalOffset (strength := strength) hm φ W W' hind t) ε‖ ≤ error ε) :
    canonicalTerminalMixedCumulantInput (strength := strength) hm φ W W' hind operator C t := by
  letI : IsProbabilityMeasure (p : Measure Ω) := p.2
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  let F := weightedTerminalTest (strength := strength) hm φ W W' hind t
  let off := mixedTerminalOffset (strength := strength) hm φ W W' hind t
  let E := operator.effectiveObservation (coupling strength) Finset.univ F off
  let Y := canonicalTerminalMixedKernelObservation (strength := strength) hm φ W W' hind operator t
  have hObs (ε : ℝ) (ω : Ω) : E ε ω = W.evaluate (M.noiseDirection t) ω + Y ε ω :=
    canonicalTerminalMixed_effectiveObservation_eq (strength := strength) hm φ W W' hind operator t ht ε ω
  have hY (ε : ℝ) : Measurable (Y ε) := by
    have hMeas := operator.measurable_effectiveObservation (coupling strength) Finset.univ F off
      (fun _ ↦ (W.measurable_evaluate (M.noiseDirection t)).add measurable_const) ε
    have hYEq : Y ε = fun ω ↦ E ε ω - W.evaluate (M.noiseDirection t) ω := by
      funext ω
      rw [hObs]
      abel
    rw [hYEq]
    exact hMeas.sub (W.measurable_evaluate (M.noiseDirection t))
  exact PhaseScreeningCumulantInput.ofTerminalScalarRG hstrength hcrit hY data hObs _ _ error hError hScreen

end PhysicalTerminalCumulants

end
end FixedMass
