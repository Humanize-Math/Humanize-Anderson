import Critical.TransitArcLegScale
import Critical.TransitArcLegTailRates

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology
set_option maxHeartbeats 210000

variable {N ξ C α κ M A d : ℝ}


structure TailWindow (C α ξ κ N : ℝ) : Prop where
  rates : TailRates C α ξ κ
  large : 1 ≤ N
  scale : 24 ≤ legLimit ξ N
  price : 2*N^(ξ/32)*Real.exp (4*κ) ≤ legLimit ξ N
  width : C*Real.log N ≤ α/2*legLimit ξ N

theorem TailRates.window (h : TailRates C α ξ κ) :
    ∀ᶠ N in atTop, TailWindow C α ξ κ N := by
  have ha : 0 < α := by linarith only [h.positive,h.decay]
  have hx := h.loss
  have hu := isLittleO_log_rpow_atTop (show 0 < ξ/16 by positivity)
  have he := (hu.tendsto_div_nhds_zero.const_mul C)
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (1:ℝ),he.eventually (ge_mem_nhds (half_pos ha)),
    (tendsto_rpow_atTop (show 0 < ξ/16 by positivity)).eventually (eventually_ge_atTop 24),
    (tendsto_rpow_atTop (show 0 < ξ/32 by positivity)).eventually
      (eventually_ge_atTop (2*Real.exp (4*κ)))] with N hn hl hu hv
  have hp := zero_lt_one.trans_le hn
  refine ⟨h,hn,hu,?_,?_⟩
  · rw [mul_right_comm,legLimit,show ξ/16 = ξ/32+ξ/32 by ring,Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  rw [← mul_div_assoc] at hl
  exact (div_le_iff₀ (by positivity : 0 < N^(ξ/16))).mp hl

theorem TailWindow.distant (h : TailWindow C α ξ κ N) (hd : legLimit ξ N ≤ d) :
    N^C*Real.exp (-α*d) ≤ Real.exp (-κ*d) := by
  have ha : 0 < α := by linarith only [h.rates.positive,h.rates.decay]
  have hp := zero_lt_one.trans_le h.large
  have hd' : 0 ≤ d := by linarith only [h.scale,hd]
  rw [Real.rpow_def_of_pos hp,← Real.exp_add,Real.exp_le_exp]
  linarith only [h.width,mul_le_mul_of_nonneg_left hd (half_pos ha).le,
    mul_le_mul_of_nonneg_right h.rates.decay hd',mul_nonneg h.rates.positive.le hd']

end Critical.LinearFlow.Meter
