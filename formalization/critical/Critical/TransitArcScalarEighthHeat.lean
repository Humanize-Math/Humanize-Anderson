import Critical.TangentFlowSpaceNumbers
import Critical.JointCellScalar

/-! A logarithmic price at the observed length is absorbed by the available
power at the board length, uniformly for lengths between N and 2 N. -/
noncomputable section
namespace Critical.Tangent.Cubic.Warm
open Filter Topology Shield.Alarm.OffBall.Source
set_option maxHeartbeats 550000

private theorem price_eight {M : ℝ} (hm : 1 ≤ M) (hl : 1 ≤ Real.log M) :
    Arc.Scale.price M 8 * Real.sqrt M ≤ 48*(Real.log M)^4 := by
  have hp := zero_lt_one.trans_le hm
  have h₀ := zero_lt_one.trans_le hl
  have he : (Arc.Scale.price M 8 * Real.sqrt M)^2 = (1+Real.log M)^8 + 8 := by
    rw [mul_pow,Arc.Scale.price_sq hm,Real.sq_sqrt hp.le,scalar]
    push_cast
    field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [he]
  have hv := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log M)
    (show 1+Real.log M ≤ 2*Real.log M by linarith only [hl]) 8
  linarith only [hv,one_le_pow₀ hl (n:=8)]

theorem heat_eighth {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ {M g : ℝ}, N ≤ M → M ≤ 2*N → 0 < g →
      1 ≤ g*Real.sqrt M → C*Arc.Scale.price M 8 ≤ reach N*g/2 := by
  have he : Tendsto (fun M => 192*C*((Real.log M)^4/reach M)) atTop (𝓝 0) := by
    unfold reach
    simpa only [Real.rpow_natCast,mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ)
        (by norm_num : (0:ℝ) < 1/40000000)).tendsto_div_nhds_zero.const_mul (192*C))
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))).and (he.eventually (ge_mem_nhds zero_lt_one)))
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (1:ℝ)] with N hN hn
  intro M g hl hu hg hz
  have hp := zero_lt_one.trans_le hn
  have hm := hn.trans hl
  have hv := zero_lt_one.trans_le hm
  have hr : 0 < reach N := by unfold reach; positivity
  have hr' : 0 < reach M := by unfold reach; positivity
  obtain ⟨hlog,hb⟩ := h₀ M (hN.trans hl)
  change 192*C*((Real.log M)^4/reach M) ≤ 1 at hb
  rw [← mul_div_assoc,div_le_iff₀ hr',one_mul] at hb
  have hh : reach M ≤ 2*reach N := by
    unfold reach
    refine (Real.rpow_le_rpow hv.le hu (by norm_num : (0:ℝ) ≤ 1/40000000)).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num)) (by positivity)
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hv)
  linarith only [hb,hh,mul_le_mul_of_nonneg_left (price_eight hm hlog) hc,
    mul_le_mul_of_nonneg_left hz hr.le]

end Critical.Tangent.Cubic.Warm
