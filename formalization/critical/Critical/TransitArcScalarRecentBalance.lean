import Critical.TransitArcScalarRecentTime

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


variable {u : ℝ}

theorem recent_balance (hn : Wide N) (hs : 0 ≤ σ)
    (hu : u = recent N r t) (hx : Real.exp (r-t) ≤ 1/(H)^2) :
    1024*((H)^15*σ)*(radiusTime u/radiusTime t)+
      4160*(σ/(H)^35)*(t-u) + 66*(σ/N) ≤
        σ*(1/(H)^28/4+(H)^14*Real.exp (r-t)) := by
  obtain ⟨hl,_,ht⟩ := recent_time hn hu
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hv := zero_lt_one.trans_le hh
  have he : Real.exp (r-t)^2 ≤ 1/(H)^2*Real.exp (r-t) := by
    rw [sq];exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
  have ha : 1024*((H)^15*σ)*(radiusTime u/radiusTime t) ≤
      1024*(σ/(H)^33)+σ*((H)^14*Real.exp (r-t)) := by
    refine (mul_le_mul_of_nonneg_left (ht.trans (add_le_add le_rfl he))
      (show 0 ≤ 1024*((H)^15*σ) by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) ?_
    · field_simp;ring
    exact le_trans (le_of_eq (by field_simp;ring))
      ((mul_le_mul_of_nonneg_right (show 1024 ≤ H by linarith only [hn.2.1])
        (show 0 ≤ σ*(H)^13*Real.exp (r-t) by positivity)).trans_eq (by ring))
  have hb : 4160*(σ/(H)^35)*(t-u) ≤ 99840*(σ/(H)^34) :=
    (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by field_simp;ring)
  have hc (i : ℕ) (hi : 29 ≤ i) : σ/(H)^i ≤ σ/(H)^29 :=
    div_le_div_of_nonneg_left hs (by positivity) (pow_le_pow_right₀ hh hi)
  have hd : σ/N ≤ σ/(H)^29 := by
    simpa only [hundred hp] using hc 100 (by decide)
  have hz : 101000*(σ/(H)^29) ≤ σ*(1/(H)^28/4) :=
    (mul_le_mul_of_nonneg_right (show 101000 ≤ (H)/4 by linarith only [hn.2.1])
      (show 0 ≤ σ/(H)^29 by positivity)).trans_eq (by field_simp;ring)
  linarith only [ha,hb,hc 33 (by decide),hc 34 (by decide),hd,hz,
    show 0 ≤ σ/(H)^29 by positivity]

theorem angle_balance (hn : Wide N) (hs : 0 ≤ σ) (ht : t ≤ u) :
    64*((σ/(H)^35)*(u-t)+σ/N) ≤ σ*((1+(u-t))/(H)^28/4) := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hv := zero_lt_one.trans_le hh
  have hc (i : ℕ) (hi : 29 ≤ i) : σ/(H)^i ≤ σ/(H)^29 :=
    div_le_div_of_nonneg_left hs (by positivity) (pow_le_pow_right₀ hh hi)
  have hd : σ/N ≤ σ/(H)^29 := by
    simpa only [hundred hp] using hc 100 (by decide)
  rw [mul_add]
  refine le_trans (b:=64*(σ/(H)^29*(u-t)) + 64*(σ/(H)^29))
    (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc 35 (by decide))
      (sub_nonneg.mpr ht)) (by norm_num)) (mul_le_mul_of_nonneg_left hd (by norm_num))) ?_
  have h₀ : 0 ≤ 1+(u-t) := by linarith only [ht]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right (show 64 ≤ (H)/4 by linarith only [hn.2.1])
      (show 0 ≤ σ/(H)^29*(1+(u-t)) by positivity)).trans_eq (by field_simp;ring))

end Critical.Tangent.Cubic.Feed.Scalar
