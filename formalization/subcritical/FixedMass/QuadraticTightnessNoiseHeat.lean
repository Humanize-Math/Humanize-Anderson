import FixedMass.QuadraticTightnessCovarianceLocalization
import FixedMass.PhysicalHeatKernelForm
import PAM4D.PhysicalDiagram
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The heat-smoothed microscopic-noise slot in the mixed cumulants. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance normNoiseHeat_unitVolumeProbability : IsProbabilityMeasure (volume : Measure UnitTorus) where
  measure_univ := by rw [torusVolume4]; norm_num

/-- The two heat factors in a pointwise kernel entry of `S Z S`. -/
def unitHeatNoiseTest {t : ℝ} (ht : 0 < t) (x y : UnitTorus) : C(UnitTorus, ℝ) :=
  ⟨fun z ↦ compactTorusHeat4 1 t (x - z) * compactTorusHeat4 1 t (y - z),
   ((uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_id)).mul
    ((uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_id))⟩

theorem physicalHeatSmoothedKernel_mul_re {t : ℝ} (ht : 0 < t) (v : C(UnitTorus, ℂ))
    (x y : UnitTorus) :
    (physicalHeatSmoothedKernel ht (torusMultiplication v) (x, y)).re =
      ∫ z, unitHeatNoiseTest ht x y z * (v z).re := by
  let a := physicalHeatVector ht x
  let b := physicalHeatVector ht y
  let c := torusMultiplication v b
  change (⟪a, c⟫_ℂ).re = _
  have hI : Integrable (fun z : UnitTorus ↦ ⟪a z, c z⟫_ℂ) volume :=
    MeasureTheory.L2.integrable_inner a c
  have hRe : (∫ z, ⟪a z, c z⟫_ℂ).re = ∫ z, (⟪a z, c z⟫_ℂ).re := (integral_re hI).symm
  rw [MeasureTheory.L2.inner_def, hRe]
  apply integral_congr_ae
  filter_upwards [eventuallyEq_physicalHeatVector ht x, eventuallyEq_physicalHeatVector ht y,
    torusMultiplication_coe v b] with z hA hB hC
  change a z = torusHeatKernel 1 t (x, z) at hA
  change b z = torusHeatKernel 1 t (y, z) at hB
  change c z = v z * b z at hC
  rw [hC, hA, hB, RCLike.inner_apply]
  change (v z * torusHeatKernel 1 t (y, z) * star (torusHeatKernel 1 t (x, z))).re = _
  simp only [torusHeatKernel, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
    unitHeatNoiseTest, ContinuousMap.coe_mk]
  ring

theorem physicalHeatSmoothedKernel_mul_smul_re {t : ℝ} (ht : 0 < t) (v : C(UnitTorus, ℂ))
    (g : ℝ) (x y : UnitTorus) :
    (physicalHeatSmoothedKernel ht (torusMultiplication ((g : ℂ) • v)) (x, y)).re =
      g * ∫ z, unitHeatNoiseTest ht x y z * (v z).re := by
  rw [physicalHeatSmoothedKernel_mul_re, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z ↦ by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring

/-- Each literal `S (g ξ_ε) S` kernel entry is the evaluation of the
original white noise against the mollification of the two heat factors. -/
theorem ae_physicalHeatSmoothed_microscopicNoise_eq_evaluate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (g : ℝ) (x y : UnitTorus) :
    (fun ω ↦ (physicalHeatSmoothedKernel ht
      (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x, y)).re) =ᵐ[P]
      fun ω ↦ g * W.evaluate (∫ z, unitHeatNoiseTest ht x y z • φ.test hε z) ω := by
  have h := ae_integral_mollified_actual_noise_test W φ hε (unitHeatNoiseTest ht x y)
  filter_upwards [h] with ω hω
  rw [physicalHeatSmoothedKernel_mul_smul_re, hω]

private theorem euclideanHeat4_le_exp_mul_doubled {t d : ℝ} (ht : 0 < t)
    (z : Coordinates 4) (hd : d ^ 2 ≤ squareSum z) :
    euclideanHeat4 t z ≤ (4 * Real.exp (-(d ^ 2) / (8 * t))) * euclideanHeat4 (2 * t) z := by
  let C := ((4 * Real.pi * t) ^ 2)⁻¹
  have hExp : Real.exp (-squareSum z / (4 * t)) ≤
      Real.exp (-(d ^ 2) / (8 * t) + -squareSum z / (4 * (2 * t))) := by
    apply Real.exp_le_exp.mpr
    rw [show -squareSum z / (4 * t) = -squareSum z / (8 * t) +
      -squareSum z / (4 * (2 * t)) by field_simp; ring]
    exact add_le_add_right (div_le_div_of_nonneg_right (neg_le_neg hd) (by positivity)) _
  calc
    _ ≤ C * Real.exp (-(d ^ 2) / (8 * t) + -squareSum z / (4 * (2 * t))) :=
      mul_le_mul_of_nonneg_left hExp (by dsimp only [C]; positivity)
    _ = _ := by
      rw [Real.exp_add, euclideanHeat4]
      dsimp only [C]
      field_simp [Real.pi_ne_zero, ht.ne']
      ring

/-- A Gaussian heat bound on the physical unit torus follows by reserving
half of the Euclidean heat exponent to bound each periodized lift. -/
theorem exists_unitTorusHeat_gaussian_bound : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x : UnitTorus,
      compactTorusHeat4 1 t x ≤ A * t⁻¹ ^ 2 * Real.exp (-(dist x 0 ^ 2) / (8 * t)) := by
  obtain ⟨C, hC, hUnif⟩ := periodHeat4Real_uniform
  refine ⟨8 * C, by positivity, ?_⟩
  intro t ht ht₁ x
  let u := torusRepresentative4 1 x
  let d := dist x (0 : UnitTorus)
  let a := 4 * Real.exp (-(d ^ 2) / (8 * t))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have htD : 0 < 2 * t := by positivity
  have hLift (k : Grid 4) : d ^ 2 ≤ squareSum (u + gridPoint 1 k) := by
    let z := u + gridPoint 1 k
    have hZ : torusProjection4 1 z = x :=
      (torusProjection4_add_grid 1 u k).trans (torusProjection4_representative 1 x)
    have h := torusProjection4_dist_le_lift 1 z
    rw [hZ] at h
    have hSq := sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg (squareSum z)) |>.2 h
    have hZnn : 0 ≤ squareSum z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sq_sqrt hZnn] at hSq
    exact hSq
  have hRaw : periodHeat4 1 t u ≤ ENNReal.ofReal a * periodHeat4 1 (2 * t) u := by
    unfold periodHeat4 periodize
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal (euclideanHeat4_le_exp_mul_doubled ht _ (hLift k))
  have hD : periodHeat4Real 1 t u ≤ a * periodHeat4Real 1 (2 * t) u := by
    exact (by simpa only [periodHeat4Real, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] using
      ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (periodHeat4_finite zero_lt_one htD u)).ne hRaw)
  have hTime : (2 * t)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 4 ≤ 2 * t⁻¹ ^ 2 := by
    have h₁ : (2 * t)⁻¹ ≤ t⁻¹ := (inv_le_inv₀ htD ht).2 (by linarith)
    have h₂ : (1 : ℝ)⁻¹ ≤ t⁻¹ := (inv_le_inv₀ zero_lt_one ht).2 ht₁
    have h₁' := pow_le_pow_left₀ (inv_nonneg.mpr htD.le) h₁ 2
    have h₂' := pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one : (0 : ℝ) ≤ 1)) h₂ 2
    simp only [inv_one, one_pow] at h₂' ⊢
    exact (add_le_add h₁' h₂').trans_eq (by ring)
  change periodHeat4Real 1 t u ≤ _
  refine hD.trans ?_
  calc
    _ ≤ a * (C * ((2 * t)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 4)) :=
      mul_le_mul_of_nonneg_left (hUnif zero_lt_one htD u) ha
    _ ≤ a * (C * (2 * t⁻¹ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTime hC) ha
    _ = _ := by dsimp only [a, d]; ring

private theorem integral_unitTorusHeat_shift {t : ℝ} (ht : 0 < t) (x : UnitTorus) :
    (∫ z, compactTorusHeat4 1 t (x - z)) = 1 := by
  have hEven (z : UnitTorus) : compactTorusHeat4 1 t (x - z) = compactTorusHeat4 1 t (z - x) := by
    rw [← neg_sub, compactTorusHeat4_even]
  simp_rw [hEven]
  rw [integral_sub_right_eq_self, compactTorusHeat4_mass 1 ht]

private theorem unitHeatNoiseTest_nonneg {t : ℝ} (ht : 0 < t) (x y z : UnitTorus) :
    0 ≤ unitHeatNoiseTest ht x y z :=
  mul_nonneg (periodHeat4Real_nonneg _ _ _) (periodHeat4Real_nonneg _ _ _)

/-- The L² norm of the product of the two heat factors in dimension four. -/
theorem unitHeatNoiseTest_toLp_norm_le {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (hHeat : ∀ z : UnitTorus,
      compactTorusHeat4 1 t z ≤ A * t⁻¹ ^ 2 * Real.exp (-(dist z 0 ^ 2) / (8 * t)))
    (x y : UnitTorus) :
    ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ (unitHeatNoiseTest ht x y)‖ ≤
      Real.sqrt (A ^ 3) * t⁻¹ ^ 3 * Real.exp (-(dist x y ^ 2) / (32 * t)) := by
  let ν : Measure UnitTorus := volume
  let H (z : UnitTorus) := compactTorusHeat4 1 t z
  let f := unitHeatNoiseTest ht x y
  let F := ContinuousMap.toLp 2 ν ℝ f
  let B := A * t⁻¹ ^ 2
  let D := Real.exp (-(dist x y ^ 2) / (16 * t))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hNN (z : UnitTorus) : 0 ≤ H z := periodHeat4Real_nonneg _ _ _
  have hBound (z : UnitTorus) : H z ≤ B := (hHeat z).trans (mul_le_of_le_one_right hB
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  have hProd (z : UnitTorus) : f z ≤ B ^ 2 * D := by
    let a := dist x z
    let b := dist y z
    have hTri : dist x y ≤ a + b := by simpa only [a, b, dist_comm z y] using dist_triangle x z y
    have hAB : 0 ≤ a + b := add_nonneg dist_nonneg dist_nonneg
    have hDist : dist x y ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) :=
      ((sq_le_sq₀ dist_nonneg hAB).mpr hTri).trans (by nlinarith [sq_nonneg (a - b)])
    have hXZ : dist (x - z) 0 = a := by rw [dist_zero_right, ← dist_eq_norm]
    have hYZ : dist (y - z) 0 = b := by rw [dist_zero_right, ← dist_eq_norm]
    have hExp : Real.exp (-(a ^ 2) / (8 * t) + -(b ^ 2) / (8 * t)) ≤ D := by
      apply Real.exp_le_exp.mpr
      change -(a ^ 2) / (8 * t) + -(b ^ 2) / (8 * t) ≤ -(dist x y ^ 2) / (16 * t)
      have h := div_le_div_of_nonneg_right (neg_le_neg hDist) (by positivity : 0 ≤ 16 * t)
      convert h using 1
      field_simp [ht.ne']
      ring
    calc
      f z = H (x - z) * H (y - z) := rfl
      _ ≤ (B * Real.exp (-(a ^ 2) / (8 * t))) * (B * Real.exp (-(b ^ 2) / (8 * t))) :=
        mul_le_mul (by simpa only [H, B, hXZ] using hHeat (x - z))
          (by simpa only [H, B, hYZ] using hHeat (y - z)) (hNN _) (by positivity)
      _ = B ^ 2 * Real.exp (-(a ^ 2) / (8 * t) + -(b ^ 2) / (8 * t)) := by
        rw [Real.exp_add]
        ring
      _ ≤ B ^ 2 * D := mul_le_mul_of_nonneg_left hExp (sq_nonneg _)
  have hSq (z : UnitTorus) : f z ^ 2 ≤ (B ^ 3 * D) * H (x - z) := by
    calc
      _ ≤ (B ^ 2 * D) * f z := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hProd z) (unitHeatNoiseTest_nonneg ht x y z)
      _ ≤ (B ^ 2 * D) * (H (x - z) * B) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hD)
        exact mul_le_mul_of_nonneg_left (hBound (y - z)) (hNN _)
      _ = _ := by ring
  have hF : ⇑F =ᵐ[ν] f := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν f
  have hH : Continuous (fun z : UnitTorus ↦ (B ^ 3 * D) * H (x - z)) :=
    continuous_const.mul ((uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_id))
  have hInt : (∫ z, f z ^ 2 ∂ν) ≤ B ^ 3 * D := by
    refine (integral_mono ((f.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (hH.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hSq).trans_eq ?_
    rw [integral_const_mul, integral_unitTorusHeat_shift ht x, mul_one]
  apply (sq_le_sq₀ (norm_nonneg F) (by positivity)).mp
  rw [realL2_norm_sq_eq_integral F,
    integral_congr_ae (hF.mono fun _ h ↦ congrArg (fun r : ℝ ↦ r ^ 2) h)]
  refine hInt.trans_eq ?_
  dsimp only [B, D]
  simp only [mul_pow, Real.sq_sqrt (pow_nonneg hA 3)]
  rw [pow_two (Real.exp _), ← Real.exp_add]
  rw [show -(dist x y ^ 2) / (32 * t) + -(dist x y ^ 2) / (32 * t) =
    -(dist x y ^ 2) / (16 * t) by field_simp; ring]
  ring

/-- Even moments of the actual rescaled `S Z S` kernel with the heat
Gaussian providing the spatial decay. Here `t = r²`, hence `t³ = r⁶`. -/
theorem exists_integral_heat_microscopicNoise_even_abs_moment_le :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
      {ε t : ℝ}, 0 < ε → ∀ (ht : 0 < t), t ≤ 1 →
      ∀ (g : ℝ) (x y : UnitTorus) (n : ℕ),
      (∫ ω, |t ^ 3 * (physicalHeatSmoothedKernel ht
        (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x, y)).re| ^ (2 * n) ∂P) ≤
        (C * Real.sqrt (2 * n) * |g| * Real.exp (-(dist x y ^ 2) / (32 * t))) ^ (2 * n) := by
  obtain ⟨A, hA, hHeat⟩ := exists_unitTorusHeat_gaussian_bound
  refine ⟨Real.sqrt (A ^ 3), Real.sqrt_nonneg _, ?_⟩
  intro Ω _ P _ W φ ε t hε ht ht₁ g x y n
  let f := unitHeatNoiseTest ht x y
  let Q (ω : Ω) := ∫ z, f z * (φ.sample W ε ω z).re
  let B := Real.sqrt (A ^ 3) * t⁻¹ ^ 3 * Real.exp (-(dist x y ^ 2) / (32 * t))
  have hTest : ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f‖ ≤ B :=
    unitHeatNoiseTest_toLp_norm_le hA ht (hHeat ht ht₁) x y
  have hMoment : (∫ ω, |Q ω| ^ (2 * n) ∂P) ≤ (Real.sqrt (2 * n) * B) ^ (2 * n) :=
    (integral_mollified_actual_noise_even_abs_moment_le W φ hε f n).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hTest (Real.sqrt_nonneg _)) _)
  have hF (ω : Ω) :
      t ^ 3 * (physicalHeatSmoothedKernel ht
        (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x, y)).re = (t ^ 3 * g) * Q ω := by
    rw [physicalHeatSmoothedKernel_mul_smul_re, mul_assoc]
  have hAbs (ω : Ω) : |(t ^ 3 * g) * Q ω| ^ (2 * n) =
      |t ^ 3 * g| ^ (2 * n) * |Q ω| ^ (2 * n) := by rw [abs_mul, mul_pow]
  simp_rw [hF, hAbs]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hMoment (pow_nonneg (abs_nonneg _) _)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le 3)]
  dsimp only [B]
  field_simp [ht.ne']
  ring

private def unitHeatBallCutoff {t : ℝ} (_ht : 0 < t) (x : UnitTorus) (N : ℝ) :
    C(UnitTorus, ℝ) :=
  ⟨fun z ↦ max 0 (min 1 (N + 1 - dist z x / Real.sqrt t)),
    continuous_const.max (continuous_const.min (continuous_const.sub
      ((continuous_id.dist continuous_const).div_const _)))⟩

private theorem unitHeatBallCutoff_nonneg {t : ℝ} (ht : 0 < t) (x z : UnitTorus) (N : ℝ) :
    0 ≤ unitHeatBallCutoff ht x N z := le_max_left _ _

private theorem unitHeatBallCutoff_le_one {t : ℝ} (ht : 0 < t) (x z : UnitTorus) (N : ℝ) :
    unitHeatBallCutoff ht x N z ≤ 1 := max_le zero_le_one (min_le_left _ _)

private theorem unitHeatBallCutoff_one {t : ℝ} (ht : 0 < t) (x z : UnitTorus) {N : ℝ}
    (hNear : dist z x ≤ N * Real.sqrt t) : unitHeatBallCutoff ht x N z = 1 := by
  have h := (div_le_iff₀ (Real.sqrt_pos.mpr ht)).2 hNear
  change max 0 (min 1 (N + 1 - dist z x / Real.sqrt t)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem unitHeatBallCutoff_zero {t : ℝ} (ht : 0 < t) (x z : UnitTorus) {N : ℝ}
    (hFar : (N + 1) * Real.sqrt t ≤ dist z x) : unitHeatBallCutoff ht x N z = 0 := by
  have h := (le_div_iff₀ (Real.sqrt_pos.mpr ht)).2 hFar
  change max 0 (min 1 (N + 1 - dist z x / Real.sqrt t)) = 0
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

/-- Restrict both heat factors using cutoffs equal to one on the radius
`N √t` balls and supported in the radius `(N+1) √t` balls. -/
def unitLocalizedHeatNoiseTest {t : ℝ} (ht : 0 < t) (x y : UnitTorus) (N : ℝ) :
    C(UnitTorus, ℝ) := (unitHeatBallCutoff ht x N * unitHeatBallCutoff ht y N) * unitHeatNoiseTest ht x y

theorem unitLocalizedHeatNoiseTest_zero_outside_leftBall {t : ℝ} (ht : 0 < t)
    (x y z : UnitTorus) (N : ℝ) (hz : z ∉ Metric.closedBall x ((N + 1) * Real.sqrt t)) :
    unitLocalizedHeatNoiseTest ht x y N z = 0 := by
  have hFar := le_of_lt (lt_of_not_ge (fun h ↦ hz (Metric.mem_closedBall.mpr h)))
  simp only [unitLocalizedHeatNoiseTest, ContinuousMap.mul_apply, unitHeatBallCutoff_zero ht x z hFar,
    zero_mul]

/-- A localized `S Z S` approximation uses only white-noise data in the
enlarged spatial support of the mollified heat test. -/
theorem ae_localizedHeatNoiseTest_zero_outside_enlargedBall
    (φ : UnitTorusMollifier) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x y : UnitTorus) (N : ℝ) :
    ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall x ((N + 1) * Real.sqrt t + ε * φ.radius) →
      (∫ u, unitLocalizedHeatNoiseTest ht x y N u • φ.test hε u : RealTorusL2) z = 0 :=
  φ.integral_smul_test_zero_outside_ball hε (unitLocalizedHeatNoiseTest ht x y N) x
    ((N + 1) * Real.sqrt t) (fun z hz ↦ unitLocalizedHeatNoiseTest_zero_outside_leftBall ht x y z N hz)

private theorem unitTorusL2_norm_le_of_sq_le_heat {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (f : C(UnitTorus, ℝ)) (x : UnitTorus)
    (hPoint : ∀ z, f z ^ 2 ≤ C * compactTorusHeat4 1 t (x - z)) :
    ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f‖ ≤ Real.sqrt C := by
  let ν : Measure UnitTorus := volume
  let q := ContinuousMap.toLp 2 ν ℝ f
  have hq : ⇑q =ᵐ[ν] f := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν f
  apply (sq_le_sq₀ (norm_nonneg q) (Real.sqrt_nonneg C)).mp
  rw [realL2_norm_sq_eq_integral q,
    integral_congr_ae (hq.mono fun _ h ↦ congrArg (fun r : ℝ ↦ r ^ 2) h), Real.sq_sqrt hC]
  have hH : Continuous (fun z : UnitTorus ↦ C * compactTorusHeat4 1 t (x - z)) :=
    continuous_const.mul ((uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_id))
  refine (integral_mono ((f.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (hH.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) hPoint).trans_eq ?_
  rw [integral_const_mul, integral_unitTorusHeat_shift ht x, mul_one]

/-- The deterministic L² error of restricting the two heat factors. -/
theorem unitHeatNoiseTest_sub_localized_toLp_norm_le {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (hHeat : ∀ z : UnitTorus,
      compactTorusHeat4 1 t z ≤ A * t⁻¹ ^ 2 * Real.exp (-(dist z 0 ^ 2) / (8 * t)))
    (x y : UnitTorus) {N : ℝ} (hN : 0 ≤ N) :
    ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ
      (unitHeatNoiseTest ht x y - unitLocalizedHeatNoiseTest ht x y N)‖ ≤
      Real.sqrt (A ^ 3) * t⁻¹ ^ 3 * Real.exp (-(N ^ 2) / 16) := by
  let H (z : UnitTorus) := compactTorusHeat4 1 t z
  let f := unitHeatNoiseTest ht x y
  let F := f - unitLocalizedHeatNoiseTest ht x y N
  let B := A * t⁻¹ ^ 2
  let D := Real.exp (-(N ^ 2) / 8)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hNN (z : UnitTorus) : 0 ≤ H z := periodHeat4Real_nonneg _ _ _
  have hBound (z : UnitTorus) : H z ≤ B := (hHeat z).trans (mul_le_of_le_one_right hB
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  have hFarBound (v z : UnitTorus) (hFar : N * Real.sqrt t < dist z v) : H (v - z) ≤ B * D := by
    have hSquare := (sq_le_sq₀ (mul_nonneg hN (Real.sqrt_nonneg t)) dist_nonneg).mpr hFar.le
    rw [mul_pow, Real.sq_sqrt ht.le] at hSquare
    have hDist : dist (v - z) 0 = dist z v := by rw [dist_zero_right, ← dist_eq_norm, dist_comm]
    refine (hHeat (v - z)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
    change -(dist (v - z) 0 ^ 2) / (8 * t) ≤ -(N ^ 2) / 8
    rw [hDist, div_le_iff₀ (by positivity)]
    linarith only [hSquare, show -(N ^ 2) / 8 * (8 * t) = -(N ^ 2 * t) by ring]
  have hDiff (z : UnitTorus) : 0 ≤ F z ∧ F z ≤ f z := by
    change 0 ≤ f z - (unitHeatBallCutoff ht x N z * unitHeatBallCutoff ht y N z) * f z ∧
      f z - (unitHeatBallCutoff ht x N z * unitHeatBallCutoff ht y N z) * f z ≤ f z
    have hP₀ := mul_nonneg (unitHeatBallCutoff_nonneg ht x z N) (unitHeatBallCutoff_nonneg ht y z N)
    have hP₁ := mul_le_one₀ (unitHeatBallCutoff_le_one ht x z N) (unitHeatBallCutoff_nonneg ht y z N)
      (unitHeatBallCutoff_le_one ht y z N)
    exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left (unitHeatNoiseTest_nonneg ht x y z) hP₁),
      sub_le_self _ (mul_nonneg hP₀ (unitHeatNoiseTest_nonneg ht x y z))⟩
  have hProd (z : UnitTorus) : F z ≤ B ^ 2 * D := by
    by_cases hX : dist z x ≤ N * Real.sqrt t
    · by_cases hY : dist z y ≤ N * Real.sqrt t
      · change f z - (unitHeatBallCutoff ht x N z * unitHeatBallCutoff ht y N z) * f z ≤ B ^ 2 * D
        rw [unitHeatBallCutoff_one ht x z hX, unitHeatBallCutoff_one ht y z hY, one_mul, one_mul, sub_self]
        positivity
      · refine (hDiff z).2.trans ?_
        change H (x - z) * H (y - z) ≤ B ^ 2 * D
        exact (mul_le_mul (hBound (x - z)) (hFarBound y z (lt_of_not_ge hY)) (hNN _) hB).trans_eq (by ring)
    · refine (hDiff z).2.trans ?_
      change H (x - z) * H (y - z) ≤ B ^ 2 * D
      exact (mul_le_mul (hFarBound x z (lt_of_not_ge hX)) (hBound (y - z)) (hNN _)
        (mul_nonneg hB hD)).trans_eq (by ring)
  have hSq (z : UnitTorus) : F z ^ 2 ≤ (B ^ 3 * D) * H (x - z) := by
    calc
      _ ≤ (B ^ 2 * D) * f z := by
        rw [pow_two]
        exact mul_le_mul (hProd z) (hDiff z).2 (hDiff z).1 (mul_nonneg (sq_nonneg _) hD)
      _ ≤ (B ^ 2 * D) * (H (x - z) * B) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hD)
        exact mul_le_mul_of_nonneg_left (hBound (y - z)) (hNN _)
      _ = _ := by ring
  have h := unitTorusL2_norm_le_of_sq_le_heat ht (by positivity : 0 ≤ B ^ 3 * D) F x hSq
  refine h.trans_eq ?_
  dsimp only [B, D]
  rw [Real.sqrt_mul (pow_nonneg hB 3), mul_pow, Real.sqrt_mul (pow_nonneg hA 3),
    show (t⁻¹ ^ 2) ^ 3 = (t⁻¹ ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hExp : Real.exp (-(N ^ 2) / 8) = (Real.exp (-(N ^ 2) / 16)) ^ 2 := by
    rw [pow_two (Real.exp (-(N ^ 2) / 16)), ← Real.exp_add]
    congr 1
    ring
  rw [hExp, Real.sqrt_sq (Real.exp_nonneg _)]

/-- The actual localized Z slot has Gaussian truncation error and depends
on white noise in a physical ball enlarged only by the mollifier radius. -/
theorem exists_integral_heat_microscopicNoise_localization_error_le :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
      {ε t : ℝ}, 0 < ε → ∀ (ht : 0 < t), t ≤ 1 →
      ∀ (x y : UnitTorus) {N : ℝ}, 0 ≤ N → ∀ n : ℕ,
      (∫ ω, |t ^ 3 * ((physicalHeatSmoothedKernel ht (torusMultiplication (φ.sample W ε ω)) (x, y)).re -
          (∫ z, unitLocalizedHeatNoiseTest ht x y N z * (φ.sample W ε ω z).re))| ^ (2 * n) ∂P) ≤
        (C * Real.sqrt (2 * n) * Real.exp (-(N ^ 2) / 16)) ^ (2 * n) := by
  obtain ⟨A, hA, hHeat⟩ := exists_unitTorusHeat_gaussian_bound
  refine ⟨Real.sqrt (A ^ 3), Real.sqrt_nonneg _, ?_⟩
  intro Ω _ P _ W φ ε t hε ht ht₁ x y N hN n
  let f := unitHeatNoiseTest ht x y
  let g := unitLocalizedHeatNoiseTest ht x y N
  let B := Real.sqrt (A ^ 3) * t⁻¹ ^ 3 * Real.exp (-(N ^ 2) / 16)
  let Q (ω : Ω) := (∫ z, f z * (φ.sample W ε ω z).re) - ∫ z, g z * (φ.sample W ε ω z).re
  have hNorm : ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ (f - g)‖ ≤ B :=
    unitHeatNoiseTest_sub_localized_toLp_norm_le hA ht (hHeat ht ht₁) x y hN
  have hMoment : (∫ ω, |Q ω| ^ (2 * n) ∂P) ≤ (Real.sqrt (2 * n) * B) ^ (2 * n) :=
    (integral_mollified_actual_noise_difference_even_abs_moment_le W φ hε f g n).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)) _)
  have hP (ω : Ω) :
      (physicalHeatSmoothedKernel ht (torusMultiplication (φ.sample W ε ω)) (x, y)).re -
          (∫ z, unitLocalizedHeatNoiseTest ht x y N z * (φ.sample W ε ω z).re) = Q ω := by
    rw [physicalHeatSmoothedKernel_mul_re]
  have hAbs (ω : Ω) : |t ^ 3 * Q ω| ^ (2 * n) =
      (t ^ 3) ^ (2 * n) * |Q ω| ^ (2 * n) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le 3), mul_pow]
  simp_rw [hP, hAbs]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hMoment (by positivity)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  dsimp only [B]
  field_simp [ht.ne']
  ring

private theorem eLpNorm_nat_le_of_even_abs_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → ℝ) (hF : AEStronglyMeasurable F P) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hI : Integrable (fun ω ↦ |F ω| ^ (2 * n)) P)
    (hMoment : (∫ ω, |F ω| ^ (2 * n) ∂P) ≤ B ^ (2 * n)) :
    eLpNorm F n P ≤ ENNReal.ofReal B := by
  by_cases hn : n = 0
  · simp [hn]
  let k := 2 * n
  have hk : 0 < k := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hn)
  have hk₀ : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnk : (n : ℝ≥0∞) ≤ k := by exact_mod_cast (show n ≤ k by dsimp only [k]; omega)
  have hIntegral : (∫⁻ ω, ‖F ω‖ₑ ^ (k : ℝ) ∂P) ≤ ENNReal.ofReal (B ^ k) := by
    have h := ENNReal.ofReal_le_ofReal hMoment
    rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) _)] at h
    change (∫⁻ ω, ENNReal.ofReal (|F ω| ^ k) ∂P) ≤ ENNReal.ofReal (B ^ k) at h
    have hEq (ω : Ω) : ENNReal.ofReal (|F ω| ^ k) = ‖F ω‖ₑ ^ (k : ℝ) := by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg (F ω)), ← Real.norm_eq_abs, ofReal_norm_eq_enorm]
    simpa only [hEq] using h
  refine (eLpNorm_le_eLpNorm_of_exponent_le hnk hF).trans ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm hk₀ (by simp), ENNReal.toReal_natCast]
  refine (ENNReal.rpow_le_rpow hIntegral (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_pow hB, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    mul_one_div, div_self hkR.ne', ENNReal.rpow_one]

/-- White-noise scalar observations have the same square-root moment
bound in the actual probability Lᵖ seminorm. -/
theorem whiteNoise_terminal_eLpNorm_nat_le
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure X} (W : WhiteNoiseLaw ν P) (a : Lp ℝ 2 ν) (n : ℕ) :
    eLpNorm (W.evaluate a) n P ≤ ENNReal.ofReal (Real.sqrt (2 * n) * ‖a‖) :=
  eLpNorm_nat_le_of_even_abs_integral _ (W.measurable_evaluate a).aestronglyMeasurable n
    (by positivity) (W.integrable_even_abs a n) (whiteNoise_terminal_even_abs_moment_le W a n)

theorem norm_mollified_averagedTest_le
    (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) (f : C(UnitTorus, ℝ)) :
    ‖∫ z, f z • φ.test hε z‖ ≤ ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f‖ := by
  rw [φ.integral_smul_test_eq_haarMollifiedScalarTest hε]
  exact norm_haarMollifiedScalarTest_le _ _ _ (φ.pairingProfile_nonneg hε) (φ.pairingProfile_mass hε)

/-- The microscopic-noise slot has the literal Lᵖ bound used by the
mixed-cumulant estimates. -/
theorem exists_eLpNorm_rescaled_heat_microscopicNoise_le :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
      {ε t : ℝ}, 0 < ε → ∀ (ht : 0 < t), t ≤ 1 →
      ∀ (g : ℝ) (x y : UnitTorus) (n : ℕ),
      eLpNorm (fun ω ↦ t ^ 3 * (physicalHeatSmoothedKernel ht
        (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x, y)).re) n P ≤
        ENNReal.ofReal (C * Real.sqrt (2 * n) * |g| * Real.exp (-(dist x y ^ 2) / (32 * t))) := by
  obtain ⟨A, hA, hHeat⟩ := exists_unitTorusHeat_gaussian_bound
  refine ⟨Real.sqrt (A ^ 3), Real.sqrt_nonneg _, ?_⟩
  intro Ω _ P _ W φ ε t hε ht ht₁ g x y n
  let f := unitHeatNoiseTest ht x y
  let a : RealTorusL2 := ∫ z, f z • φ.test hε z
  let b := t ^ 3 * g
  let D := Real.sqrt (A ^ 3) * t⁻¹ ^ 3 * Real.exp (-(dist x y ^ 2) / (32 * t))
  have hAE : (fun ω ↦ t ^ 3 * (physicalHeatSmoothedKernel ht
      (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x, y)).re) =ᵐ[P] b • W.evaluate a :=
    (ae_physicalHeatSmoothed_microscopicNoise_eq_evaluate W φ hε ht g x y).mono fun ω h ↦ by
      change t ^ 3 * (physicalHeatSmoothedKernel ht
        (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x, y)).re = b * W.evaluate a ω
      exact (congrArg (t ^ 3 * ·) h).trans (mul_assoc _ _ _).symm
  have ha : ‖a‖ ≤ D := (norm_mollified_averagedTest_le φ hε f).trans
    (unitHeatNoiseTest_toLp_norm_le hA ht (hHeat ht ht₁) x y)
  rw [eLpNorm_congr_ae hAE, eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Real.norm_eq_abs]
  refine (mul_le_mul_left' ((whiteNoise_terminal_eLpNorm_nat_le W a n).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)))) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  dsimp only [b, D]
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le 3)]
  field_simp [ht.ne']
  ring

/-- The literal localization error of the rescaled microscopic-noise
slot in the probability Lᵖ seminorm. -/
theorem exists_eLpNorm_rescaled_heat_microscopicNoise_localization_error_le :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
      {ε t : ℝ}, 0 < ε → ∀ (ht : 0 < t), t ≤ 1 →
      ∀ (b : ℝ) (x y : UnitTorus) {N : ℝ}, 0 ≤ N → ∀ n : ℕ,
      eLpNorm (fun ω ↦ t ^ 3 * (physicalHeatSmoothedKernel ht
        (torusMultiplication ((b : ℂ) • φ.sample W ε ω)) (x, y)).re -
          (t ^ 3 * b) * ∫ z, unitLocalizedHeatNoiseTest ht x y N z * (φ.sample W ε ω z).re) n P ≤
        ENNReal.ofReal (C * Real.sqrt (2 * n) * |b| * Real.exp (-(N ^ 2) / 16)) := by
  obtain ⟨A, hA, hHeat⟩ := exists_unitTorusHeat_gaussian_bound
  refine ⟨Real.sqrt (A ^ 3), Real.sqrt_nonneg _, ?_⟩
  intro Ω _ P _ W φ ε t hε ht ht₁ b x y N hN n
  let ν : Measure UnitTorus := volume
  let f := unitHeatNoiseTest ht x y
  let g := unitLocalizedHeatNoiseTest ht x y N
  let a : RealTorusL2 := ∫ z, (f - g) z • φ.test hε z
  let c := t ^ 3 * b
  let D := Real.sqrt (A ^ 3) * t⁻¹ ^ 3 * Real.exp (-(N ^ 2) / 16)
  have hI (ω : Ω) :
      (∫ z, f z * (φ.sample W ε ω z).re ∂ν) - (∫ z, g z * (φ.sample W ε ω z).re ∂ν) =
        ∫ z, (f - g) z * (φ.sample W ε ω z).re ∂ν := by
    have hRe := Complex.continuous_re.comp (φ.sample W ε ω).continuous
    have hF : Integrable (fun z ↦ f z * (φ.sample W ε ω z).re) ν :=
      (f.continuous.mul hRe).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hG : Integrable (fun z ↦ g z * (φ.sample W ε ω z).re) ν :=
      (g.continuous.mul hRe).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa only [ContinuousMap.sub_apply, sub_mul, Pi.sub_apply] using (integral_sub hF hG).symm
  have hF (ω : Ω) :
      t ^ 3 * (physicalHeatSmoothedKernel ht
        (torusMultiplication ((b : ℂ) • φ.sample W ε ω)) (x, y)).re -
          (t ^ 3 * b) * ∫ z, unitLocalizedHeatNoiseTest ht x y N z * (φ.sample W ε ω z).re =
      c * ∫ z, (f - g) z * (φ.sample W ε ω z).re ∂ν := by
    rw [← hI, physicalHeatSmoothedKernel_mul_smul_re]
    dsimp only [c, f, g]
    ring
  have hAE : (fun ω ↦ t ^ 3 * (physicalHeatSmoothedKernel ht
        (torusMultiplication ((b : ℂ) • φ.sample W ε ω)) (x, y)).re -
          (t ^ 3 * b) * ∫ z, unitLocalizedHeatNoiseTest ht x y N z * (φ.sample W ε ω z).re) =ᵐ[P]
      c • W.evaluate a :=
    (ae_integral_mollified_actual_noise_test W φ hε (f - g)).mono fun ω h ↦
      (hF ω).trans (congrArg (c * ·) h)
  have ha : ‖a‖ ≤ D := (norm_mollified_averagedTest_le φ hε (f - g)).trans
    (unitHeatNoiseTest_sub_localized_toLp_norm_le hA ht (hHeat ht ht₁) x y hN)
  rw [eLpNorm_congr_ae hAE, eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Real.norm_eq_abs]
  refine (mul_le_mul_left' ((whiteNoise_terminal_eLpNorm_nat_le W a n).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)))) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  dsimp only [c, D]
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le 3)]
  field_simp [ht.ne']
  ring

end
end FixedMass
