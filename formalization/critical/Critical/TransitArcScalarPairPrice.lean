import Critical.TransitArcScalarCloseEntry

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


theorem plain_factor (hn : Wide N) (r t : ℝ) :
    2*(cornerCost N r t 77*(1/(H)^99)+1/(H)^99*cornerCost N r t 77)
      + 1/(H)^98*(1/(H)^99*(1/(H)^99)) ≤ 5*cornerCost N r t 125 := by
  have h₀ := corner_times (r:=r) (t:=t) hn (by decide : 125 ≤ 99+77)
  have h₁ := corner_unit hn (by decide : 125+100 ≤ 98+(99+99)) r t
  rw [pow_add,pow_add,← one_div_mul_one_div,← one_div_mul_one_div] at h₁
  linarith only [h₀,h₁]

theorem marked_factor (hn : Wide N) (hs : 0 ≤ σ) (r t : ℝ) :
    2*(cornerCost N r t 77*(σ*(1/(H)^38))+1/(H)^99*(σ*cornerCost N r t 18))
      + 1/(H)^98*(1/(H)^99*(σ*(1/(H)^38))) ≤ σ*(5*cornerCost N r t 115) := by
  have h₀ := corner_times (r:=r) (t:=t) hn (by decide : 115 ≤ 38+77)
  have h₁ := corner_times (r:=r) (t:=t) hn (by decide : 115 ≤ 99+18)
  have h₂ := corner_unit hn (by decide : 115+100 ≤ 98+(99+38)) r t
  rw [pow_add,pow_add,← one_div_mul_one_div,← one_div_mul_one_div] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₀ hs,mul_le_mul_of_nonneg_left h₁ hs,
    mul_le_mul_of_nonneg_left h₂ hs]

structure ClosePair (p N σ r t : ℝ) (x y : Column) : Prop where
  plain : CloseEntry p (1/Origin.root N^99) (cornerCost N r t 77) x.1 y.1
  marked : CloseEntry p (σ*(1/Origin.root N^38)) (σ*cornerCost N r t 18) x.2 y.2

def DoubleBound (W N σ r t : ℝ) (x y : Column) : Prop :=
  ‖x.1 - y.1‖ ≤ W*(5*cornerCost N r t 125) ∧
  ‖x.2 - y.2‖ ≤ W*(σ*(10*cornerCost N r t 115))

theorem ClosePair.cross_bound {p q W : ℝ} {w z : ℂ} {X X' Y Y' : Column}
    (hn : Wide N) (hs : 0 ≤ σ) (hw : 0 ≤ W)
    (h : ClosePair p N σ r t X X') (g : ClosePair q N σ r t Y Y')
    (hc : ‖w‖ ≤ 2*W*(p*q)) (hd : ‖w-z‖ ≤ W*(1/(H)^98)) :
    DoubleBound W N σ r t (w • cross X Y) (z • cross X' Y') := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hr : 0 ≤ 1/(H)^98 := by positivity
  have ht := mul_le_mul_of_nonneg_left (marked_factor hn hs r t) hw
  constructor
  · exact (h.plain.product g.plain hw hr hc hd).trans
      (mul_le_mul_of_nonneg_left (plain_factor hn r t) hw)
  have h₁ := (h.plain.product g.marked hw hr hc hd).trans ht
  have h₂ := (g.plain.product h.marked hw hr (by rw [mul_comm q p];exact hc) hd).trans ht
  simp only [Prod.smul_snd,smul_eq_mul,cross]
  rw [mul_add,mul_add,add_sub_add_comm,mul_comm X.2 Y.1,mul_comm X'.2 Y'.1]
  exact (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))

end Critical.Tangent.Cubic.Feed.Scalar
