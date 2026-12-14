import FixedMass.PhysicalCoarsePointClipError
import FixedMass.NonlinearScheduleLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The cutoff error is negligible uniformly on the separations
needed for the weighted rough norm. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

theorem strength_div_le_of_roughThreshold_le {strength L z : ℝ} {k : ℕ}
    (hstrength : 0 < strength) (hL : 1 ≤ L) (hz : roughThreshold strength L k ≤ z) :
    strength/L ≤ z := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLr : L^(-(1:ℝ)) ≤ L^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h := mul_le_mul_of_nonneg_left hLr hstrength.le
  rw [Real.rpow_neg hL₀.le,Real.rpow_one,← div_eq_mul_inv] at h
  refine h.trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := k)
    (le_add_of_nonneg_right (Real.log_nonneg hL)))).trans ?_)
  simpa only [roughThreshold,show -(1/2:ℝ) = -1/2 by ring] using hz

set_option maxHeartbeats 1500000 in
theorem eventually_physicalClippedPointHeatTensor_error_le {D B γ strength : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hγ : 0 < γ) (hstrength : 0 < strength) :
    ∀ᶠ L : ℝ in atTop, ∀ {k : ℕ} {z d : ℝ}, 1 ≤ k → roughThreshold strength L k ≤ z →
      z ≤ 1 → 0 ≤ d → d ≤ D*(1+|Real.log z|) →
      B*(1+d)^16*((L^(-20:ℝ))⁻¹)^6*Real.exp (-γ*(L^(-20:ℝ))⁻¹) ≤ z/16 := by
  let A := 1+20+|Real.log strength|+1/2
  let G := 16*B*(1+2*D*A)^16/strength
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hLim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (137:ℝ) γ hγ).const_mul G
  rw [mul_zero] at hLim
  filter_upwards [hLim.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),eventually_ge_atTop (1:ℝ)]
    with L hSmall hL
  intro k z d hk hz hz₁ hd hDL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLog₀ := Real.log_nonneg hL
  have hq : (1:ℝ)*L^(-(20:ℝ)) ≤ 1 := by rw [one_mul]; exact Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hLog : 1+|Real.log z| ≤ A*(1+Real.log L) := by
    simpa only [A,Real.log_one,abs_zero,add_zero] using
      nonlinear_schedule_logBudget_le hL (show (0:ℝ) < 1 from zero_lt_one) hstrength hq
        (show (1:ℝ) ≤ 1 from le_rfl) hk hz hz₁
  have hW : 1+d ≤ (1+2*D*A)*L := by
    have hLlog : 1+Real.log L ≤ 2*L := by linarith only [hL,Real.log_le_self hL₀.le]
    have h₀ : d ≤ (2*D*A)*L := calc
      d ≤ D*(1+|Real.log z|) := hDL
      _ ≤ D*(A*(1+Real.log L)) := mul_le_mul_of_nonneg_left hLog hD
      _ = (D*A)*(1+Real.log L) := by ring
      _ ≤ (D*A)*(2*L) := mul_le_mul_of_nonneg_left hLlog (by positivity)
      _ = _ := by ring
    calc
      1+d ≤ L+(2*D*A)*L := add_le_add hL h₀
      _ = _ := by ring
  have hInv : (L^(-20:ℝ))⁻¹ = L^20 := by
    rw [← Real.rpow_neg hL₀.le,neg_neg]
    norm_cast
  have hPow₁ : L ≤ L^20 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (show (1:ℕ) ≤ 20 by decide))
  rw [hInv]
  have hRel : B*((1+2*D*A)*L)^16*(L^20)^6*Real.exp (-γ*L) =
      (strength/L/16)*(G*(L^(137:ℝ)*Real.exp (-γ*L))) := by
    dsimp only [G]
    rw [mul_pow,← pow_mul,show (20:ℕ)*6 = 120 by decide,
      show (137:ℝ) = ((137:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    generalize (1+2*D*A)^16 = U
    generalize hExp : Real.exp (-γ*L) = V
    have hPow : L^120*L^16 = L^136 := by rw [← pow_add]
    calc
      _ = B*U*(L^120*L^16)*V := by
        generalize L^120 = S
        generalize L^16 = T
        ring
      _ = B*U*L^136*V := by rw [hPow]
      _ = _ := by
        rw [show (137:ℕ)=136+1 by decide,pow_add L 136 1,pow_one]
        generalize L^136 = X
        field_simp [hstrength.ne',hL₀.ne']
        <;> ring
  calc
    _ ≤ B*((1+2*D*A)*L)^16*(L^20)^6*Real.exp (-γ*L) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hW 16) hB)
          (by positivity))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hPow₁ (neg_nonpos.mpr hγ.le)))
        (Real.exp_nonneg _) (by positivity)
    _ = _ := hRel
    _ ≤ strength/L/16 := mul_le_of_le_one_right (by positivity) hSmall.le
    _ ≤ _ := div_le_div_of_nonneg_right (strength_div_le_of_roughThreshold_le hstrength hL hz) (by norm_num)

theorem measureReal_centeredKernelStatistic_abs_gt_le_of_ae_approx
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Ω → ℝ} (hF : Measurable F) (hG : Integrable G μ) {a : ℝ}
    (hDiff : ∀ᵐ ω ∂μ, |F ω-G ω| ≤ a) :
    μ.real {ω | 4*a < |centeredKernelStatistic μ F ω|} ≤
      μ.real {ω | 2*a ≤ |centeredKernelStatistic μ G ω|} := by
  have hI : Integrable (fun ω ↦ F ω-G ω) μ :=
    (integrable_const a).mono' (hF.aestronglyMeasurable.sub hG.aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs] using hDiff)
  have hI' : Integrable F μ := hI.congr (ae_of_all _ fun ω ↦ rfl) |>.add hG |>.congr
    (ae_of_all _ fun ω ↦ sub_add_cancel (F ω) (G ω))
  have hMean : |(∫ ω, F ω ∂μ) - (∫ ω, G ω ∂μ)| ≤ a := by
    rw [← integral_sub hI' hG]
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω ↦ F ω-G ω)
      (by simpa only [Real.norm_eq_abs] using hDiff)
    simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using h
  have hCov : {ω | 4*a < |centeredKernelStatistic μ F ω|} ≤ᵐ[μ]
      {ω | 2*a ≤ |centeredKernelStatistic μ G ω|} := by
    filter_upwards [hDiff] with ω hω hBad
    change 4*a < |centeredKernelStatistic μ F ω| at hBad
    change 2*a ≤ |centeredKernelStatistic μ G ω|
    have hEq : centeredKernelStatistic μ F ω = centeredKernelStatistic μ G ω+
        ((F ω-G ω)-((∫ ω, F ω ∂μ)-(∫ ω, G ω ∂μ))) := by
      dsimp only [centeredKernelStatistic]
      ring
    rw [hEq] at hBad
    have h := (abs_add (centeredKernelStatistic μ G ω) _).trans
      (add_le_add_left ((abs_sub _ _).trans (add_le_add hω hMean)) _)
    linarith only [hBad,h]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hCov)

end FixedMass
