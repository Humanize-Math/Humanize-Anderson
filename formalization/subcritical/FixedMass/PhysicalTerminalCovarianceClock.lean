import FixedMass.PhysicalTerminalRough
import FixedMass.CovarianceClockReference

/-! The terminal physical logarithmic clock has asymptotic unit time,
and the exact Riccati profile yields the normalized covariance. -/

open Filter Function MeasureTheory Set
open scoped Topology

noncomputable section
namespace FixedMass

def terminalPhysicalClock (c ε : ℝ) : ℝ :=
  Real.log (terminalPhysicalRadius ε/(c*ε))

theorem terminalPhysicalClock_radius_eq {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Real.exp (terminalPhysicalClock c ε)*(c*ε) = terminalPhysicalRadius ε := by
  have hr : 0 < c*ε := mul_pos hc hε
  rw [terminalPhysicalClock,Real.exp_log (div_pos (terminalPhysicalRadius_pos ε) hr),div_mul_cancel₀ _ hr.ne']

theorem eventually_terminalPhysicalClock_formula {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ε in cutoffFilter,
      terminalPhysicalClock c ε = logCutoff ε-(Real.log (logCutoff ε)/16+Real.log c) := by
  filter_upwards [terminalLogScale_eventually_eq,tendsto_logCutoff_atTop.eventually_ge_atTop (1 : ℝ),
    self_mem_nhdsWithin] with ε hL hL₁ hε
  have hL₀ : 0 < logCutoff ε := zero_lt_one.trans_le hL₁
  have hε₀ : 0 < ε := hε
  have hR : Real.log (terminalPhysicalRadius ε) = (-1/16 : ℝ)*Real.log (logCutoff ε) := by
    unfold terminalPhysicalRadius finalRadius
    rw [hL,Real.log_rpow hL₀]
  have he : logCutoff ε = -Real.log ε := by simp only [logCutoff,one_div,Real.log_inv]
  rw [terminalPhysicalClock,Real.log_div (terminalPhysicalRadius_pos ε).ne' (mul_pos hc hε₀).ne',
    hR,Real.log_mul hc.ne' hε₀.ne']
  linarith only [he]

theorem tendsto_terminalPhysicalClock_div_logCutoff {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε ↦ terminalPhysicalClock c ε/logCutoff ε) cutoffFilter (𝓝 1) := by
  have hLog : Tendsto (fun L : ℝ ↦ Real.log L/L) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,pow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have h₁ := (hLog.comp tendsto_logCutoff_atTop).const_mul (1/16 : ℝ)
  have h₂ := (tendsto_inv_atTop_zero.comp tendsto_logCutoff_atTop).const_mul (Real.log c)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (h₁.add h₂)
  simp only [mul_zero,add_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_terminalPhysicalClock_formula hc,tendsto_logCutoff_atTop.eventually_ge_atTop (1 : ℝ)]
    with ε hT hL
  have hL₀ : (logCutoff ε) ≠ 0 := (zero_lt_one.trans_le hL).ne'
  change 1-(1/16*(Real.log (logCutoff ε)/logCutoff ε)+Real.log c*(logCutoff ε)⁻¹) = _
  rw [hT]
  field_simp [hL₀]
  <;> ring

theorem eventually_terminalPhysicalClock_mem {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ε in cutoffFilter, terminalPhysicalClock c ε ∈ Icc 0 (logCutoff ε) := by
  have hPos := (tendsto_terminalPhysicalClock_div_logCutoff hc).eventually (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hRad := tendsto_terminalPhysicalRadius_zero.eventually_le_const hc
  filter_upwards [hPos,hRad,self_mem_nhdsWithin,tendsto_logCutoff_atTop.eventually_ge_atTop (1 : ℝ)]
    with ε hPosε hRadε hε hL
  have hL₀ : 0 < logCutoff ε := zero_lt_one.trans_le hL
  have hε₀ : 0 < ε := hε
  have hT : terminalPhysicalClock c ε ≤ logCutoff ε := by
    unfold terminalPhysicalClock logCutoff
    apply Real.log_le_log (div_pos (terminalPhysicalRadius_pos ε) (mul_pos hc hε₀))
    exact (div_le_div_of_nonneg_right hRadε (mul_nonneg hc.le hε₀.le)).trans_eq (by field_simp)
  exact ⟨by simpa only [zero_mul] using ((lt_div_iff₀ hL₀).1 hPosε).le,hT⟩

theorem tendsto_normalized_terminalCovariance_of_clock_error
    {strength c : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (hc : 0 < c)
    (b : ℝ → ℂ)
    (hError : Tendsto (fun ε ↦ logCutoff ε*‖b ε-
      (covarianceClockReference strength (logCutoff ε) (terminalPhysicalClock c ε) : ℂ)‖) cutoffFilter (𝓝 0)) :
    Tendsto (fun ε ↦ b ε/(coupling strength ε : ℂ)^2) cutoffFilter
      (𝓝 ((discriminant strength)⁻¹ : ℂ)) := by
  let q (ε : ℝ) : ℂ := covarianceClockReference strength (logCutoff ε) (terminalPhysicalClock c ε)
  let L := logCutoff
  have hC : ContinuousAt (varianceFlow strength) 1 :=
    (hasDerivAt_varianceFlow hstrength hcrit (t := 1) le_rfl).continuousAt
  have hQ : Tendsto (fun ε ↦ (L ε : ℂ)*q ε) cutoffFilter (𝓝 (varianceFlow strength 1 : ℂ)) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hC.tendsto.comp (tendsto_terminalPhysicalClock_div_logCutoff hc)))
    refine h.congr' ?_
    filter_upwards [tendsto_logCutoff_atTop.eventually_ge_atTop (1 : ℝ)] with ε hL
    have hL₀ : L ε ≠ 0 := (zero_lt_one.trans_le hL).ne'
    have hL₁ : (L ε : ℂ) ≠ 0 := by exact_mod_cast hL₀
    change (varianceFlow strength (terminalPhysicalClock c ε/L ε) : ℂ) = (L ε : ℂ)*q ε
    dsimp only [q,covarianceClockReference]
    change (varianceFlow strength (terminalPhysicalClock c ε/L ε) : ℂ) =
      (L ε : ℂ)*((varianceFlow strength (terminalPhysicalClock c ε/L ε)/L ε : ℝ) : ℂ)
    rw [Complex.ofReal_div]
    field_simp [hL₁]
  have hErr : Tendsto (fun ε ↦ (L ε : ℂ)*(b ε-q ε)) cutoffFilter (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine hError.congr' ?_
    filter_upwards [tendsto_logCutoff_atTop.eventually_ge_atTop (1 : ℝ)] with ε hL
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hL)]
  have h := (hErr.add hQ).div_const ((strength : ℂ)^2)
  rw [zero_add] at h
  have he : (varianceFlow strength 1 : ℂ)/(strength : ℂ)^2 = ((discriminant strength)⁻¹ : ℂ) := by
    have hδ := discriminant_pos hstrength hcrit
    unfold varianceFlow
    rw [mul_one,← discriminant]
    push_cast
    field_simp [hstrength.ne',hδ.ne'] <;> ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [tendsto_logCutoff_atTop.eventually_ge_atTop (1 : ℝ)] with ε hL
  have hL₀ : 0 < L ε := zero_lt_one.trans_le hL
  have hg : (coupling strength ε : ℂ)^2 = (strength : ℂ)^2/(L ε : ℂ) := by
    rw [← Complex.ofReal_pow,coupling,div_pow,Real.sq_sqrt hL₀.le,Complex.ofReal_div,Complex.ofReal_pow]
  rw [hg]
  field_simp [hstrength.ne',hL₀.ne']
  <;> ring

end FixedMass
