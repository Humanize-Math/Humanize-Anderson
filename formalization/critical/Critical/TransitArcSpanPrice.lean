import Critical.TransitArcLegPoint
import Critical.JointCellScalar

noncomputable section
namespace Critical.LinearFlow.Meter
open Filter Topology Shield.Alarm.OffBall.Source
set_option maxHeartbeats 370000

variable {C ξ w N M : ℝ}

private theorem span_price_four {M : ℝ} (hm : 1 ≤ M) (hl : 1 ≤ Real.log M) :
    Arc.Scale.price M 4 * Real.sqrt M ≤ 48*(Real.log M)^4 := by
  have hp := zero_lt_one.trans_le hm
  have h₀ := zero_lt_one.trans_le hl
  have he : (Arc.Scale.price M 4 * Real.sqrt M)^2 = (1+Real.log M)^8 + 4 := by
    rw [mul_pow,Arc.Scale.price_sq hm,Real.sq_sqrt hp.le,scalar]
    push_cast
    field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [he]
  have hv := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log M)
    (show 1+Real.log M ≤ 2*Real.log M by linarith only [hl]) 8
  linarith only [hv,one_le_pow₀ hl (n:=8)]

def SpanPrice (C ξ N M : ℝ) :=
  8192*C*Arc.Scale.price M 4 * Real.sqrt N ≤ N^(ξ/256)

theorem span_prices (hc : 0 ≤ C) (hx : 0 < ξ) :
    ∀ᶠ N in atTop, ∀ {M : ℝ}, N ≤ M → M ≤ 2*N → SpanPrice C ξ N M := by
  let r := ξ/256
  have hr : 0 < r := by unfold r; positivity
  have he : Tendsto (fun M => (8192*C*48*2^r)*((Real.log M)^4/M^r)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) hr).tendsto_div_nhds_zero.const_mul
        (8192*C*48*2^r))
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))).and (he.eventually (ge_mem_nhds zero_lt_one)))
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (1:ℝ)] with N hN hn M hl hu
  have hm := hn.trans hl
  have hp := zero_lt_one.trans_le hm
  obtain ⟨hlog,hb⟩ := h₀ M (hN.trans hl)
  change 8192*C*48*2^r*((Real.log M)^4/M^r) ≤ 1 at hb
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hb
  have hh := Real.rpow_le_rpow hp.le hu hr.le
  rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hn)] at hh
  have hg := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (Arc.Scale.pos hm 4).le
  unfold SpanPrice
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^r)
  change _ ≤ (2:ℝ)^r * N^r
  linarith only [hb,hh,mul_le_mul_of_nonneg_left (hg.trans (span_price_four hm hlog))
    (show 0 ≤ 8192*C*2^r by positivity)]

theorem SpanPrice.pay (e : SpanPrice C ξ N M) (hw : 0 < w) (hn : 0 < N) :
    2*w^2*(C*Arc.Scale.price M 4 / w^6) ≤
      w^2*(Real.sqrt N)⁻¹/blockScale w*N^(ξ/256) := by
  unfold SpanPrice at e
  have h : blockScale w = 4096*w^6 := by unfold blockScale; ring
  rw [h]
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ w^8 by positivity)]

end Critical.LinearFlow.Meter
