import FixedMass.PhysicalTerminalCovarianceClock
import FixedMass.ScaleBudget

/-! The screened start changes the normalized shooting clock by a
vanishing logarithmic correction. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem physicalRare_screenedStart_fraction_of_observed_scale
    {I : Type*} {l : Filter I} {c tLim : ℝ} (hc : 0 < c)
    (ε T v : I → ℝ) (hε : ∀ i, 0 < ε i) (hεlim : Tendsto ε l cutoffFilter)
    (hTop : ∀ᶠ i in l, c*ε i*Real.exp (T i) ≤ terminalPhysicalRadius (ε i))
    (hStart : ∀ᶠ i in l, v i = T i-20*Real.log (logCutoff (ε i)))
    (hFraction : Tendsto (fun i ↦ scaleFraction (ε i) c (c*ε i*Real.exp (T i))) l (𝓝 tLim)) :
    Tendsto (fun i ↦ v i/logCutoff (ε i)) l (𝓝 tLim) ∧
      ∀ᶠ i in l, v i ≤ logCutoff (ε i) := by
  let L (i : I) := logCutoff (ε i)
  have hL : Tendsto L l atTop := tendsto_logCutoff_atTop.comp hεlim
  have hT : ∀ᶠ i in l, T i ≤ L i := by
    filter_upwards [hTop,hεlim.eventually (eventually_terminalPhysicalClock_mem hc)] with i hi hS
    have hr : 0 < c*ε i := mul_pos hc (hε i)
    have h := terminalPhysicalClock_radius_eq hc (hε i)
    rw [← h,mul_comm (c*ε i)] at hi
    exact (Real.exp_le_exp.mp (le_of_mul_le_mul_right hi hr)).trans hS.2
  have hObs : Tendsto (fun i ↦ T i/L i) l (𝓝 tLim) := hFraction.congr' (by
    filter_upwards [hT,hL.eventually_ge_atTop (1:ℝ)] with i hi hL₁
    have hr : 0 < c*ε i := mul_pos hc (hε i)
    have hL₀ : 0 < L i := zero_lt_one.trans_le hL₁
    change min 1 (Real.log (c*ε i*Real.exp (T i)/(c*ε i))/L i) = T i/L i
    rw [mul_comm (c*ε i),mul_div_cancel_right₀ _ hr.ne',Real.log_exp,min_eq_right]
    exact (div_le_one hL₀).2 hi)
  have hLog : Tendsto (fun L : ℝ ↦ Real.log L/L) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,pow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hErr : Tendsto (fun i ↦ 20*(Real.log (L i)/L i)) l (𝓝 0) := by
    simpa only [mul_zero] using (hLog.comp hL).const_mul 20
  have hSeen : Tendsto (fun i ↦ T i/L i-20*(Real.log (L i)/L i)) l (𝓝 tLim) := by
    simpa only [sub_zero] using hObs.sub hErr
  refine ⟨hSeen.congr' (hStart.mono fun i hi ↦ ?_),?_⟩
  · change T i/L i-20*(Real.log (L i)/L i) = v i/L i
    rw [hi]
    ring
  · filter_upwards [hStart,hT,hL.eventually_ge_atTop (1:ℝ)] with i hs hi hLi
    rw [hs]
    exact (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg hLi))).trans hi

end FixedMass

