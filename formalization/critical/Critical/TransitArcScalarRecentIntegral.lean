import Critical.TransitArcScalarLocalForce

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


open Warm (shade shade_pos shade_le smooth)
open TwoLoop.Return.Difference.Fourth (remainder)
open Set
variable {tick : ℕ → ℝ} {i j : ℕ} {F G : ℕ → ℝ → I → ℝ} {D : ℝ} {k : I}

def pay (s : ℝ) (k : I) := shade s k^2*s

theorem pay_pos (hs : 0 < s) (k : I) : 0 < pay s k :=
  mul_pos (sq_pos_of_pos (shade_pos _ _)) hs

theorem earlier_radius (h : r ≤ t) : radiusTime r ≤ radiusTime t :=
  pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h) _

def offset (F : ℕ → ℝ → I → ℝ) (k : I) (i : ℕ) (u : ℝ) := remainder (F i u) k

theorem recent_integral (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : t ∈ Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j) (ht : radiusTime t ≤ 1)
    (hf : Each tick i j r t (fun l x =>
      (∀ k, HasDerivAt (fun z => F l z k) (G l x k) x) ∧
      LocalForce (G l x) (radiusTime x) D)) (k : I) :
    pay (radiusTime t) k * |offset F k j t| ≤ pay (radiusTime t) k * |offset F k i r| +
      4160*D*(t-r) + pay (radiusTime t) k*jumps tick (offset F k) i j := by
  have hw := pay_pos (pos t) k
  have he := weighted_integrate (f:=offset F k) (g:=offset G k)
    (D:=4160*D) hm hi hj hs hn hw (by
      intro l hl x hx hu
      obtain ⟨ha,hb⟩ := hf l hl x hx hu
      refine ⟨Cubic.remainder_deriv (U:=F l) ha k,?_⟩
      rw [Real.norm_eq_abs,pay,mul_assoc]
      exact hb.price (pos x).le (earlier_radius hu.2) ht k)
  rw [Real.norm_eq_abs] at he
  have h₀ := abs_add_le (offset F k j t - offset F k i r) (offset F k i r)
  rw [sub_add_cancel] at h₀
  linarith only [he,mul_le_mul_of_nonneg_left h₀ hw.le]

theorem angle_integral (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : t ∈ Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j)
    (hf : Each tick i j r t (fun l x =>
      (∀ k, HasDerivAt (fun z => F l z k) (G l x k) x) ∧
      LocalForce (G l x) (radiusTime x) D)) :
    ‖Match.project (F j t) - Match.project (F i r)‖ ≤ D*(t-r) +
      jumps tick (fun n y => Match.project (F n y)) i j := by
  simpa only [one_mul] using weighted_integrate (f:=fun n y => Match.project (F n y))
    (g:=fun n y => Match.project (G n y)) (D:=D) hm hi hj hs hn zero_lt_one (by
      intro l hl x hx hu
      obtain ⟨ha,hb⟩ := hf l hl x hx hu
      rw [one_mul]
      exact ⟨Cubic.projected_deriv (U:=F l) ha,hb.1⟩)

end Critical.Tangent.Cubic.Feed.Scalar
