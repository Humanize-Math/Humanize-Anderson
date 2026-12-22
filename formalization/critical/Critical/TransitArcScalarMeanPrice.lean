import Critical.TransitArcScalarThirdCap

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


variable {A D W Z₀ B₀ R : ℝ}

theorem three_cost (hn : Wide N) (hs : 0 ≤ σ) (hw : 0 ≤ W)
    (hz : Z₀ ≤ 12*(1/(H)^91))
    (hb : B₀ ≤ σ*(14*(1/(H)^28)+12*((H)^14*Real.exp (r-t))))
    (ha : A ≤ cornerCost N r t 96*W) (ha' : A ≤ 1/(H)^148*W)
    (hd : D ≤ σ*cornerCost N r t 36*W)
    (h₀ : 0 ≤ A) (h₁ : 0 ≤ D) :
    Z₀*A ≤ cornerCost N r t 124*W ∧
    Z₀*D+B₀*A+16*σ*(4*cornerCost N r t 121*W) ≤ σ*(cornerCost N r t 114*W) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw₀ := mul_nonneg hs hw
  constructor
  · have hc := (corner_times (r:=r) (t:=t) hn (by decide : 125 ≤ 91+96))
    have hu := corner_absorb (r:=r) (t:=t) hn (by decide : 124+1 ≤ 125)
      (by linarith only [hn.2.1] : 12 ≤ H)
    refine (mul_le_mul hz ha h₀ (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hc hw,mul_le_mul_of_nonneg_right hu hw]
  have h₂ : Z₀*D ≤ 12*(σ*W*cornerCost N r t 115) := by
    refine (mul_le_mul hz hd h₁ (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (corner_times (r:=r) (t:=t)
      hn (by decide : 115 ≤ 91+36)) hw₀]
  have h₃ : B₀*A ≤ 26*(σ*W*cornerCost N r t 115) := by
    refine (mul_le_mul_of_nonneg_right hb h₀).trans ?_
    have he : (H)^14*Real.exp (r-t)*(1/(H)^148) ≤ cornerCost N r t 115 := by
      have hp := zero_lt_one.trans_le hn.1
      refine le_trans (b:=1/(H)^134*Real.exp (r-t)) (le_of_eq ?_) ?_
      · field_simp;ring
      unfold cornerCost
      exact mul_le_mul (cheaper hn (by decide))
        (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le (by positivity)
    have h₄ := mul_le_mul_of_nonneg_left ha (show 0 ≤ σ*(1/(H)^28) by positivity)
    have h₅ := mul_le_mul_of_nonneg_left ha'
      (show 0 ≤ σ*((H)^14*Real.exp (r-t)) by positivity)
    have h₆ := mul_le_mul_of_nonneg_right (corner_times (r:=r) (t:=t)
      hn (by decide : 115 ≤ 28+96)) hw₀
    linarith only [h₄,h₅,h₆,mul_le_mul_of_nonneg_right he hw₀]
  have h₄ := mul_le_mul_of_nonneg_right (corner_le hn (by decide : 115 ≤ 121) r t) hw₀
  have h₅ := mul_le_mul_of_nonneg_right (corner_absorb (r:=r) (t:=t) hn
    (by decide : 114+1 ≤ 115) (by linarith only [hn.2.1] : 102 ≤ H)) hw₀
  linarith only [h₂,h₃,h₄,h₅]

end Critical.Tangent.Cubic.Feed.Scalar
