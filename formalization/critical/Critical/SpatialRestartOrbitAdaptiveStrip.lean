import Critical.SpatialRestartOrbitAdaptiveFlat

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open Shield.Alarm.Mass
open scoped FixedMass
set_option maxHeartbeats 600000

variable {ξ ε κ δ β B N M A : ℝ}


variable {C α γ : ℝ}

theorem TailRates.adaptive (h : TailRates C α ξ κ) (he : 0 < ε) (hx : 32*ε ≤ ξ) :
    ∀ᶠ N in atTop, TailWindow C (α/N^ε) ξ (κ/N^ε) N := by
  have ha : 0 < α := by linarith only [h.positive,h.decay]
  have hw : 0 < ξ/16-ε := by linarith only [he,hx]
  have h₀ := (isLittleO_log_rpow_atTop hw).tendsto_div_nhds_zero.const_mul C
  rw [mul_zero] at h₀
  filter_upwards [h.window,h₀.eventually (ge_mem_nhds (half_pos ha))] with N hf hu
  have hn := zero_lt_one.trans_le hf.large
  have hb : κ/N^ε ≤ κ := div_le_self h.positive.le (Real.one_le_rpow hf.large he.le)
  refine ⟨⟨div_pos h.positive (by positivity),h.cost,h.loss,?_,?_,?_⟩,
    hf.large,hf.scale,le_trans ?_ hf.price,?_⟩
  · rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right h.decay (by positivity)
  · rw [←mul_div_assoc,div_mul_eq_mul_div,div_right_comm α]
    exact div_le_div_of_nonneg_right h.medium (by positivity)
  · rw [←mul_div_assoc,div_mul_eq_mul_div,div_right_comm α,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h.close (by positivity)
  · gcongr
  rw [←mul_div_assoc,div_le_iff₀ (by positivity),Real.rpow_sub hn] at hu
  exact hu.trans_eq (by unfold legLimit; ring)

theorem adaptive_strip (hc : 0 ≤ C) (ha : 0 < α) (hx : 0 < ξ) (he : 0 < ε)
    (hu : 512*ε ≤ ξ) : ∃ ρ > (0:ℝ),
    ∀ᶠ N in atTop, StripWindow C (α/N^ε) ξ (ρ/N^ε) N ∧ FlatWindow (ρ/N^ε) ξ N := by
  obtain ⟨κ,hk⟩ := tail_rates hc ha (half_pos hx)
  obtain ⟨γ,K,hs⟩ := strip_rules
  obtain ⟨ρ,hr⟩ := strip_rates hs.positive hk.positive
  refine ⟨ρ,hr.positive,?_⟩
  have hh : Tendsto (legLimit (ξ/2)) atTop atTop :=
    tendsto_rpow_atTop (show 0 < ξ/2/16 by positivity)
  filter_upwards [hk.adaptive he (by linarith only [he,hu]),
    hh.eventually (eventually_ge_atTop (4*K)),adaptive_flat hr.positive hx he hu]
    with N hw hn hf
  have hp := zero_lt_one.trans_le hw.large
  have hh : legLimit ξ N = legLimit (ξ/2) N * legLimit (ξ/2) N := by
    unfold legLimit
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have h₀ : 0 ≤ legLimit (ξ/2) N := by linarith only [hw.scale]
  have hr' : StripRates γ (κ/N^ε) (ρ/N^ε) := by
    have hu := div_le_self hr.positive.le (Real.one_le_rpow hw.large he.le)
    refine ⟨div_pos hr.positive (by positivity),by linarith only [hu,hr.space],?_⟩
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hr.window (by positivity)
  refine ⟨⟨γ,κ/N^ε,K,hs,hr',hw,?_,?_⟩,hf⟩
  · rw [hh]
    exact mul_le_mul_of_nonneg_right (by linarith only [hw.scale]) h₀
  rw [hh]
  exact mul_le_mul_of_nonneg_right hn h₀

end Critical.LinearFlow.Meter

