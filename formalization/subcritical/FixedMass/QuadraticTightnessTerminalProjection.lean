import FixedMass.QuadraticTightnessTerminalAssembly
import FixedMass.QuadraticTightnessNativeProbes
import FixedMass.TerminalGoodEvent

/-!
# Terminal inverse approximation on finite tests

The exact terminal expansion is paired with low-frequency sources. The
second term only uses the doubly smoothed effective potential. This avoids
any estimate for the unsmoothed effective potential in operator norm.
-/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem terminalSmoothing_repr {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ)
    (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (terminalSmoothing α τ hα hτ f) k =
      (Real.exp (-(α * τ * squareSum (periodicFrequency 1 k))) : ℂ) *
        (torusOperatorFourierBasis 1).repr f k :=
  torusFourierMultiplier_repr _ _ _ _ _

theorem terminalSmoothing_inner_symmetric {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ)
    (f k : UnitTorusL2) :
    ⟪terminalSmoothing α τ hα hτ f, k⟫_ℂ = ⟪f, terminalSmoothing α τ hα hτ k⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (terminalSmoothing α τ hα hτ f) k,
    ← e.inner_map_map f (terminalSmoothing α τ hα hτ k), lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  change ⟪(torusOperatorFourierBasis 1).repr (terminalSmoothing α τ hα hτ f) j, e k j⟫_ℂ =
    ⟪e f j, (torusOperatorFourierBasis 1).repr (terminalSmoothing α τ hα hτ k) j⟫_ℂ
  rw [terminalSmoothing_repr, terminalSmoothing_repr]
  simp only [e, RCLike.inner_apply, map_mul, Complex.conj_ofReal, mul_comm, mul_left_comm, mul_assoc]

private def terminalLowSymbol (τ : ℝ) (k : Grid 4) : ℂ :=
  if τ * squareSum (periodicFrequency 1 k) ≤ 1 then 1 else 0

private theorem terminalLowSymbol_norm_le (τ : ℝ) (k : Grid 4) :
    ‖terminalLowSymbol τ k‖ ≤ 1 := by
  unfold terminalLowSymbol
  split <;> simp

/-- Fourier projection onto frequencies of squared size at most `τ⁻¹`. -/
def terminalLowProjection (τ : ℝ) : UnitTorusOperator :=
  torusFourierMultiplier (terminalLowSymbol τ) zero_le_one (terminalLowSymbol_norm_le τ)

theorem terminalLowProjection_repr (τ : ℝ) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (terminalLowProjection τ f) k =
      (if τ * squareSum (periodicFrequency 1 k) ≤ 1 then 1 else 0) *
        (torusOperatorFourierBasis 1).repr f k :=
  torusFourierMultiplier_repr _ _ _ _ _

theorem terminalLowProjection_norm_le (τ : ℝ) : ‖terminalLowProjection τ‖ ≤ 1 :=
  torusFourierMultiplier_norm_le _ _ _

private def terminalLowGreenSymbol (α m τ : ℝ) (k : Grid 4) : ℂ :=
  if τ * squareSum (periodicFrequency 1 k) ≤ 1 then
    (Real.exp (α * τ * squareSum (periodicFrequency 1 k)) * (massiveFrequency m k)⁻¹ : ℝ)
  else 0

private theorem terminalLowGreenSymbol_norm_le {α m τ : ℝ} (hα : 0 ≤ α) (hm : 0 < m)
    (k : Grid 4) : ‖terminalLowGreenSymbol α m τ k‖ ≤ Real.exp α / m := by
  have hx := massiveFrequency_pos hm k
  rw [terminalLowGreenSymbol]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_eq_mul_inv]
    exact mul_le_mul (Real.exp_le_exp.mpr (by
      simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left h hα))
      (inv_anti₀ hm (massiveFrequency_ge m k)) (by positivity) (by positivity)
  · simp [div_nonneg (Real.exp_pos _).le hm.le]

/-- The compensated Green operator on the retained frequencies.
No inverse heat operator is taken on the omitted frequencies. -/
def terminalLowGreen (α m τ : ℝ) (hα : 0 ≤ α) (hm : 0 < m) : UnitTorusOperator :=
  torusFourierMultiplier (terminalLowGreenSymbol α m τ)
    (div_nonneg (Real.exp_pos _).le hm.le) (terminalLowGreenSymbol_norm_le hα hm)

theorem terminalLowGreen_norm_le {α m τ : ℝ} (hα : 0 ≤ α) (hm : 0 < m) :
    ‖terminalLowGreen α m τ hα hm‖ ≤ Real.exp α / m :=
  torusFourierMultiplier_norm_le _ _ _

theorem terminalSmoothing_terminalLowGreen {α m τ : ℝ} (hα : 0 ≤ α) (hm : 0 < m)
    (hτ : 0 < τ) (f : UnitTorusL2) :
    terminalSmoothing α τ hα hτ (terminalLowGreen α m τ hα hm f) =
      bareGreen m hm (terminalLowProjection τ f) := by
  let e := (torusOperatorFourierBasis 1).repr
  apply e.injective
  ext k
  have hGreen : (torusOperatorFourierBasis 1).repr (bareGreen m hm (terminalLowProjection τ f)) k =
      ((massiveFrequency m k : ℝ) : ℂ)⁻¹ *
        (torusOperatorFourierBasis 1).repr (terminalLowProjection τ f) k := by
    rw [bareGreen, torusFreeResolvent_repr, torusFreeResolventSymbol, massiveFrequency,
      Complex.ofReal_add]
  change (torusOperatorFourierBasis 1).repr
      (terminalSmoothing α τ hα hτ (terminalLowGreen α m τ hα hm f)) k = _
  rw [terminalSmoothing_repr, hGreen, terminalLowProjection_repr]
  unfold terminalLowGreen
  rw [torusFourierMultiplier_repr, terminalLowGreenSymbol]
  split_ifs with h
  · rw [one_mul, Complex.ofReal_mul, Complex.ofReal_inv, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  · simp

/-- Every native smooth source has a low-projection error of order `τ^n`
for arbitrary natural `n`. The bound is in the physical Haar `L²`. -/
theorem exists_terminalLowProjection_native_tail (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat)
      (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ > 0,
      ‖torusInitialDataL2 F - terminalLowProjection τ (torusInitialDataL2 F)‖ ≤ B * τ ^ n := by
  obtain ⟨A, hA, hNative⟩ := unitNativeFourierCoefficient_rapidBound F hF (n + 4)
  let w (k : Grid 4) := unitTorusModeWeight (k, false)
  let b (k : Grid 4) := (w k ^ 2)⁻¹ ^ 2
  have hw (k : Grid 4) : 1 ≤ w k := one_le_unitTorusModeWeight _
  have hB (k : Grid 4) : 0 ≤ b k := sq_nonneg _
  have hB₁ (k : Grid 4) : b k ≤ 1 := by
    change (w k ^ 2)⁻¹ ^ 2 ≤ 1
    have hW : 1 ≤ w k ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one (hw k) 2
    have hInv : (w k ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hW
    simpa using pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg _)) hInv 2
  have hSumAll : Summable (fun j : RealTorusMode ↦ (unitTorusModeWeight j ^ 2)⁻¹ ^ 2) := by
    have h := ENNReal.summable_toReal unitTorusModeWeight_inverse_sum.ne
    exact h.congr fun j ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hInj : Injective (fun k : Grid 4 ↦ (k, false)) := fun _ _ h ↦ congrArg Prod.fst h
  have hSum : Summable b := hSumAll.comp_injective hInj
  have hSqSum : Summable (fun j ↦ b j ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ by
      rw [pow_two]
      exact mul_le_of_le_one_right (hB j) (hB₁ j)) hSum
  let X := ∑' j, b j ^ 2
  let D := A * Real.sqrt X
  refine ⟨D, mul_nonneg hA (Real.sqrt_nonneg _), fun τ hτ ↦ ?_⟩
  let f := torusInitialDataL2 F
  let e := (torusOperatorFourierBasis 1).repr
  let tail := f - terminalLowProjection τ f
  have hTail (j : Grid 4) : ‖e tail j‖ ≤ (A * τ ^ n) * b j := by
    change ‖((torusOperatorFourierBasis 1).repr (f - terminalLowProjection τ f)) j‖ ≤ _
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, terminalLowProjection_repr]
    split_ifs with h
    · simpa only [one_mul, sub_self, norm_zero] using
        mul_nonneg (mul_nonneg hA (pow_nonneg hτ.le _)) (hB j)
    rw [zero_mul, sub_zero, ← unitNativeFourierCoefficient_eq_repr F j]
    let c := ‖unitNativeFourierCoefficient F j‖
    have hOne : 1 ≤ τ * w j := by
      change 1 ≤ τ * (1 + squareSum (periodicFrequency 1 j))
      rw [mul_add, mul_one]
      exact (le_of_lt (lt_of_not_ge h)).trans (le_add_of_nonneg_left hτ.le)
    have hPow : 1 ≤ τ ^ n * w j ^ n := by
      rw [← mul_pow]
      simpa using pow_le_pow_left₀ zero_le_one hOne n
    have hProd : w j ^ 4 * b j = 1 := by
      simp only [b, inv_pow, ← pow_mul, show 2 * 2 = 4 by decide]
      exact mul_inv_cancel₀ (pow_ne_zero _ (zero_lt_one.trans_le (hw j)).ne')
    change c ≤ A * τ ^ n * b j
    calc
      _ ≤ (τ ^ n * w j ^ n) * c := le_mul_of_one_le_left (norm_nonneg _) hPow
      _ = ((w j ^ (n + 4) * c) * b j) * τ ^ n := by
        rw [pow_add]
        linear_combination -(τ ^ n * w j ^ n * c) * hProd
      _ ≤ _ := by
        rw [mul_right_comm A]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hNative j) (hB j)) (pow_nonneg hτ.le _)
  change ‖tail‖ ≤ D * τ ^ n
  rw [← e.norm_map]
  apply lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg _)) (pow_nonneg hτ.le _))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hSTail := (lp.memℓp (e tail)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hSTail
  calc
    _ ≤ ∑' j, (A * τ ^ n) ^ 2 * b j ^ 2 := hSTail.tsum_le_tsum (fun j ↦ by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hTail j) 2) (hSqSum.mul_left _)
    _ = _ := by
      rw [tsum_mul_left]
      change (A * τ ^ n) ^ 2 * X = (A * Real.sqrt X * τ ^ n) ^ 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ X from tsum_nonneg fun _ ↦ sq_nonneg _)]
      ring

/-- The omitted frequencies are negligible for any finite family of native
smooth tests, as soon as the corresponding scalar cutoff power is small. -/
theorem tendsto_terminalLowProjection_finite_native
    {ι J : Type*} {l : Filter ι} (τ g : ι → ℝ) (s : Finset J) (f : J → UnitTorusL2)
    (hf : ∀ j, ∃ F : C(UnitTorus, ℂ), torusInitialDataL2 F = f j ∧
      ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (n : ℕ) (hτ : ∀ᶠ i in l, 0 < τ i) (hg : ∀ᶠ i in l, 0 < g i)
    (hScale : Tendsto (fun i ↦ (g i)⁻¹ * τ i ^ n) l (𝓝 0)) :
    Tendsto (fun i ↦ (g i)⁻¹ * ∑ j ∈ s, ‖f j‖ * ‖f j - terminalLowProjection (τ i) (f j)‖)
      l (𝓝 0) := by
  choose F hF hSmooth using hf
  choose B hB hBound using fun j ↦ exists_terminalLowProjection_native_tail (F j) (hSmooth j) n
  let C := ∑ j ∈ s, ‖f j‖ * B j
  have hLim : Tendsto (fun i ↦ ((g i)⁻¹ * τ i ^ n) * C) l (𝓝 0) := by
    simpa only [zero_mul] using hScale.mul_const C
  refine squeeze_zero' ?_ ?_ hLim
  · filter_upwards [hg] with i hi
    exact mul_nonneg (inv_nonneg.mpr hi.le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · filter_upwards [hτ, hg] with i hi hiG
    have hTail j : ‖f j - terminalLowProjection (τ i) (f j)‖ ≤ B j * τ i ^ n := by
      rw [← hF j]
      exact hBound j (τ i) hi
    calc
      _ ≤ (g i)⁻¹ * ∑ j ∈ s, ‖f j‖ * (B j * τ i ^ n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hTail j) (norm_nonneg _)) (inv_nonneg.mpr hiG.le)
      _ = _ := by
        simp only [← mul_assoc, ← Finset.sum_mul, C]
        ring

private theorem terminal_logCutoff_tendsto : Tendsto logCutoff cutoffFilter atTop := by
  have h : Tendsto (fun ε : ℝ ↦ -Real.log ε) cutoffFilter atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact h.congr fun ε ↦ by simp only [logCutoff, one_div, Real.log_inv]

theorem tendsto_terminalTime_fifth_over_coupling (strength : ℝ) :
    Tendsto (fun ε ↦ (coupling strength ε)⁻¹ * ((finalRadius (logCutoff ε)) ^ 2) ^ 5)
      cutoffFilter (𝓝 0) := by
  have hL := terminal_logCutoff_tendsto
  have hPow := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 8 by norm_num)
  have h := (hPow.comp hL).const_mul strength⁻¹
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with ε hε
  let L := logCutoff ε
  change strength⁻¹ * L ^ (-(1 / 8) : ℝ) =
    (strength / Real.sqrt L)⁻¹ * ((L ^ (-1 / 16 : ℝ)) ^ 2) ^ 5
  rw [inv_div, Real.sqrt_eq_rpow, ← pow_mul, ← Real.rpow_mul_natCast hε.le]
  norm_num only [Nat.cast_ofNat, Nat.reduceMul]
  calc
    _ = strength⁻¹ * (L ^ (1 / 2 : ℝ) * L ^ (-1 / 16 * 10 : ℝ)) := by
      rw [← Real.rpow_add hε]
      congr 2
      norm_num
    _ = _ := by
      rw [div_eq_mul_inv]
      dsimp only [L]
      ring

/-- The quadratic terminal error divided by the coupling vanishes for
the manuscript's radius and roughness threshold. -/
theorem tendsto_terminalRoughSquare_over_coupling {strength : ℝ}
    (hstrength : 0 < strength) (A : ℝ) (k : ℕ) :
    Tendsto (fun ε ↦ (coupling strength ε)⁻¹ *
      (A * (finalRadius (logCutoff ε))⁻¹ ^ 2 * roughThreshold strength (logCutoff ε) k) ^ 2)
      cutoffFilter (𝓝 0) := by
  have hL := terminal_logCutoff_tendsto
  have h := ((tendsto_terminal_log_rate (2 * k)).comp hL).const_mul (A ^ 2 * strength)
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with ε hε
  let L := logCutoff ε
  have hLpos : 0 < L := hε
  have hg : coupling strength ε = strength * L ^ (-1 / 2 : ℝ) := by
    change strength / Real.sqrt L = _
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hLpos.le]
    norm_num
  have hQ := terminal_remainder_scale_eq hε hstrength.ne' k
  dsimp only at hQ
  symm
  rw [hg]
  calc
    _ = A ^ 2 * ((L ^ (-1 / 16 : ℝ))⁻¹ ^ 4 *
          (strength * L ^ (-1 / 2 : ℝ) * (1 + Real.log L) ^ k) ^ 2 /
          (strength * L ^ (-1 / 2 : ℝ))) := by
      change (strength * L ^ (-1 / 2 : ℝ))⁻¹ *
        (A * (L ^ (-1 / 16 : ℝ))⁻¹ ^ 2 *
          (strength * L ^ (-1 / 2 : ℝ) * (1 + Real.log L) ^ k)) ^ 2 = _
      rw [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hQ]
      simp only [Function.comp_apply]
      ring

theorem norm_low_test_remainder_of_factorization {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (Q G V S C W K B M : UnitTorusOperator) (q z : UnitTorusL2)
    (hSC : S * C = K * B) (hCS : C * S = B * K)
    (hExpand : Q - G = G * V * G + (G * V * K * B * W * B * K * V * G))
    (hG : ∀ x y, ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ)
    (hS : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ)
    (hC : ‖C‖ ≤ Real.sqrt τ) (hW : ‖W‖ ≤ 4 / (τ * m))
    (hM : M = S * V * S) (hz : S z = G q) :
    ‖⟪q, (Q - G) q⟫_ℂ - ⟪G q, V (G q)⟫_ℂ‖ ≤ 4 / m * ‖M‖ ^ 2 * ‖z‖ ^ 2 := by
  have hExact : Q - G =
      G * V * G + G * (V * S * C * W * C * S * V) * G := calc
    _ = G * V * G + (G * V * K * B * W * B * K * V * G) := hExpand
    _ = G * V * G + G * V * (K * B) * W * (B * K) * V * G := by simp only [mul_assoc]
    _ = G * V * G + G * V * (S * C) * W * (C * S) * V * G := by rw [hSC, hCS]
    _ = _ := by simp only [mul_assoc]
  have hPair :
      ⟪q, (Q - G) q⟫_ℂ - ⟪G q, V (G q)⟫_ℂ =
        ⟪z, (M * C * W * C * M) z⟫_ℂ := by
    rw [hExact, ContinuousLinearMap.add_apply, inner_add_right]
    simp only [hM, ContinuousLinearMap.mul_apply]
    rw [← hG q (V (G q)), add_sub_cancel_left, ← hG q, ← hz, hS z]
  have hP : ‖M * C * W * C * M‖ ≤ ‖M‖ * ‖C‖ * ‖W‖ * ‖C‖ * ‖M‖ := by
    calc
      _ ≤ ‖M * C * W * C‖ * ‖M‖ := norm_mul_le _ _
      _ ≤ (‖M * C * W‖ * ‖C‖) * ‖M‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖M * C‖ * ‖W‖) * ‖C‖) * ‖M‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  have hP' : ‖M * C * W * C * M‖ ≤ 4 / m * ‖M‖ ^ 2 := by
    refine hP.trans ?_
    calc
      _ ≤ ‖M‖ * Real.sqrt τ * (4 / (τ * m)) * Real.sqrt τ * ‖M‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hC (norm_nonneg _)) hW
              (norm_nonneg _) (by positivity)) hC (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = _ := by
        rw [show ‖M‖ * Real.sqrt τ * (4 / (τ * m)) * Real.sqrt τ * ‖M‖ =
          4 / (τ * m) * (Real.sqrt τ) ^ 2 * ‖M‖ ^ 2 by ring, Real.sq_sqrt hτ.le]
        field_simp
        ring
  rw [hPair]
  calc
    _ ≤ ‖z‖ * ‖(M * C * W * C * M) z‖ := norm_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖M * C * W * C * M‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖z‖ * (4 / m * ‖M‖ ^ 2 * ‖z‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hP' (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end
end FixedMass
