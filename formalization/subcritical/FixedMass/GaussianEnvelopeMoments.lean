import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! A tail bound for a nonnegative envelope controls all fixed moments
with one constant, as used in v9, §§3.2 and 3.3. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem lintegral_exp_half_le_of_tail (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hNonneg : ∀ ω, 0 ≤ X ω)
    {A : ℝ} (hA : 0 ≤ A)
    (hTail : ∀ t > 0, P {ω | t < X ω} ≤ ENNReal.ofReal (A * Real.exp (-t))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / 2)) ∂P) ≤ ENNReal.ofReal (1 + A) := by
  let g (t : ℝ) := (1 / 2 : ℝ) * Real.exp (t / 2)
  have hg : Continuous g := continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))
  have hg₀ (t : ℝ) : 0 ≤ g t := by unfold g; positivity
  have hDer (t : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.exp (u / 2)) (g t) t := by
    convert ((hasDerivAt_id t).div_const 2).exp using 1
    dsimp only [g, id_eq]
    ring
  have hPrimitive (u : ℝ) : (∫ t in (0)..u, g t) = Real.exp (u / 2) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hDer t) (hg.intervalIntegrable _ _)]
    norm_num
  have hLayer := lintegral_comp_eq_lintegral_meas_lt_mul P (.of_forall hNonneg) hX.aemeasurable
    (fun t _ ↦ hg.intervalIntegrable 0 t) (.of_forall hg₀)
  simp_rw [hPrimitive] at hLayer
  have hPoint (ω : Ω) : ENNReal.ofReal (Real.exp (X ω / 2)) =
      1 + ENNReal.ofReal (Real.exp (X ω / 2) - 1) := by
    have h₀ : 0 ≤ Real.exp (X ω / 2) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_nonneg (hNonneg ω) (by norm_num)))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      h₀]
    congr 1
    ring
  simp_rw [hPoint]
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ, hLayer]
  rw [ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
  apply add_le_add_left
  let f (t : ℝ) := (A / 2) * Real.exp (-(t / 2))
  have he : f = fun t : ℝ ↦ (A / 2) * Real.exp (-(1/2 : ℝ) * t) := by
    funext t
    dsimp only [f]
    rw [show -(t / 2) = -(1/2 : ℝ) * t by ring]
  have hInt : IntegrableOn f (Ioi 0) := by
    have h := integrableOn_exp_mul_Ioi (a := -(1/2 : ℝ)) (by norm_num) 0
    rw [he]
    exact h.const_mul (A / 2)
  have hf₀ (t : ℝ) : 0 ≤ f t := by unfold f; positivity
  have hf : (∫ t in Ioi 0, f t) = A := by
    rw [he, integral_const_mul, integral_exp_mul_Ioi (show -(1/2 : ℝ) < 0 by norm_num)]
    norm_num
  have hIntEq : (∫⁻ t in Ioi 0, ENNReal.ofReal (f t)) = ENNReal.ofReal A :=
    (ofReal_integral_eq_lintegral_ofReal hInt (.of_forall hf₀)).symm.trans (congrArg ENNReal.ofReal hf)
  rw [← hIntEq]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine (mul_le_mul_right' (hTail t ht) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_nonneg _))]
  congr 1
  dsimp only [f,g]
  rw [show (A * Real.exp (-t)) * (1 / 2 * Real.exp (t / 2)) =
    (A / 2) * (Real.exp (-t) * Real.exp (t / 2)) by ring,
    ← Real.exp_add, show -t + t / 2 = -(t / 2) by ring]

theorem lintegral_gaussian_envelope_exp_le (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {M A : ℝ} (hM : 0 < M) (hA : 1 ≤ A)
    (hTail : ∀ u ≥ 1, P {ω | M * u < X ω} ≤ ENNReal.ofReal (A * Real.exp (-(u ^ 2)))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω / M) ^ 2 / 2)) ∂P) ≤
      ENNReal.ofReal (1 + A * Real.exp 1) := by
  refine lintegral_exp_half_le_of_tail P ((hX.div_const M).pow_const 2) (fun _ ↦ sq_nonneg _)
    (mul_nonneg (zero_le_one.trans hA) (Real.exp_nonneg _)) ?_
  intro t ht
  by_cases ht₁ : 1 ≤ t
  · let s := Real.sqrt t
    have hs : 1 ≤ s := by simpa only [s, Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
    have hs₂ : s^2 = t := Real.sq_sqrt ht.le
    have hSet : {ω | t < (X ω / M) ^ 2} = {ω | M * Real.sqrt t < X ω} := by
      ext ω
      change (t < (X ω / M) ^ 2) ↔ M * s < X ω
      rw [← hs₂, pow_lt_pow_iff_left₀ (zero_le_one.trans hs) (div_nonneg (hX₀ ω) hM.le) (by decide : 2 ≠ 0),
        lt_div_iff₀ hM, mul_comm s M]
    rw [hSet]
    have hExp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    refine (hTail _ hs).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.sq_sqrt ht.le]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hA) hExp) (Real.exp_nonneg _)
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [measure_univ, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, ← Real.exp_add]
    exact one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (by linarith))

set_option maxHeartbeats 650000 in
theorem eLpNorm_le_of_gaussian_envelope_tail (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {M A : ℝ} (hM : 0 < M) (hA : 1 ≤ A)
    (hTail : ∀ u ≥ 1, P {ω | M * u < X ω} ≤ ENNReal.ofReal (A * Real.exp (-(u ^ 2))))
    {p : ℕ} (hp : 0 < p) :
    eLpNorm X p P ≤ ENNReal.ofReal ((1 + A * Real.exp 1) * M * Real.sqrt p) := by
  let B := M * Real.sqrt p
  let C := 1 + A * Real.exp 1
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hB : 0 < B := mul_pos hM (Real.sqrt_pos.2 hpR)
  have hC : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hA) (Real.exp_nonneg _))
  have hPoint (ω : Ω) : X ω ^ p ≤ B ^ p * Real.exp ((X ω / M) ^ 2 / 2) := by
    let u := X ω / B
    have hu : 0 ≤ u := div_nonneg (hX₀ ω) hB.le
    have hExp : u ≤ Real.exp (u ^ 2 / 2) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith only [sq_nonneg (u - 1)]
    have hB₀ : B * u = X ω := by dsimp only [u]; field_simp
    have hE : (p : ℝ) * (u ^ 2 / 2) = (X ω / M) ^ 2 / 2 := by
      dsimp only [u,B]
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hpR.le]
      field_simp
      ring
    calc
      _ = B ^ p * u ^ p := by rw [← mul_pow, hB₀]
      _ ≤ B ^ p * (Real.exp (u ^ 2 / 2)) ^ p := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hu hExp _) (pow_nonneg hB.le _)
      _ = _ := by rw [← Real.exp_nat_mul, hE]
  have hMoment : (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂P) ≤ ENNReal.ofReal ((C * B) ^ p) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (B ^ p) * ENNReal.ofReal (Real.exp ((X ω / M) ^ 2 / 2)) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg hB.le _)]
        exact ENNReal.ofReal_le_ofReal (hPoint ω)
      _ ≤ ENNReal.ofReal ((C * B) ^ p) := by
        have hExpM : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp ((X ω / M) ^ 2 / 2))) :=
          (Real.continuous_exp.measurable.comp (((hX.div_const M).pow_const (2 : ℕ)).div_const 2)).ennreal_ofReal
        rw [lintegral_const_mul _ hExpM]
        refine (mul_le_mul_left' (lintegral_gaussian_envelope_exp_le P hX hX₀ hM hA hTail) _).trans ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg hB.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        change B ^ p * C ≤ (C * B) ^ p
        rw [mul_pow C B p, mul_comm (C ^ p)]
        exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using pow_le_pow_right₀ hC (show 1 ≤ p from hp))
          (pow_nonneg hB.le _)
  rw [eLpNorm_eq_lintegral_rpow_enorm (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top p),
    ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg (hX₀ _), ← ENNReal.ofReal_pow (hX₀ _)]
  refine (ENNReal.rpow_le_rpow hMoment (by positivity : 0 ≤ 1 / (p : ℝ))).trans_eq ?_
  rw [ENNReal.ofReal_pow (mul_nonneg (zero_le_one.trans hC) hB.le), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, mul_one_div_cancel hpR.ne', ENNReal.rpow_one]
  congr 1
  dsimp only [B,C]
  ring

theorem eLpNorm_le_of_square_envelope_tail {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → E} (hY : Measurable Y) {M A : ℝ} (hM : 0 < M) (hA : 1 ≤ A)
    (hTail : ∀ u ≥ 1, P {ω | M ^ 2 * u ^ 2 < ‖Y ω‖} ≤ ENNReal.ofReal (A * Real.exp (-(u ^ 2))))
    {p : ℕ} (hp : 0 < p) :
    eLpNorm Y p P ≤ ENNReal.ofReal ((1 + A * Real.exp 1)^2 * M^2 * (2 * p)) := by
  let X (ω : Ω) := Real.sqrt ‖Y ω‖
  have hX : Measurable X := Real.continuous_sqrt.measurable.comp hY.norm
  have hX₀ (ω : Ω) : 0 ≤ X ω := Real.sqrt_nonneg _
  have hTail' (u : ℝ) (hu : 1 ≤ u) : P {ω | M * u < X ω} ≤ ENNReal.ofReal (A * Real.exp (-(u ^ 2))) := by
    refine (measure_mono ?_).trans (hTail u hu)
    intro ω hω
    have h := (Real.lt_sqrt (mul_nonneg hM.le (zero_le_one.trans hu))).1 hω
    simpa only [mul_pow] using h
  have hLp := eLpNorm_le_of_gaussian_envelope_tail P hX hX₀ hM hA hTail'
    (p := 2*p) (Nat.mul_pos (by decide) hp)
  have hSq (ω : Ω) : ‖X ω‖ ^ (2 : ℝ) = ‖Y ω‖ := by
    rw [Real.norm_of_nonneg (hX₀ ω), Real.rpow_two]
    exact Real.sq_sqrt (norm_nonneg _)
  have hId := eLpNorm_norm_rpow (μ := P) (p := (p : ℝ≥0∞)) X (q := (2 : ℝ)) (by norm_num)
  simp_rw [hSq] at hId
  rw [eLpNorm_norm] at hId
  rw [hId, ENNReal.rpow_two]
  have hTwo : (p : ℝ≥0∞) * ENNReal.ofReal 2 = ((2*p : ℕ) : ℝ≥0∞) := by
    norm_num [mul_comm]
  rw [hTwo]
  refine (pow_le_pow_left' hLp 2).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat]

end FixedMass
