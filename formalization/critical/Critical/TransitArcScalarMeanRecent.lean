import Critical.TransitArcScalarRecentTurn
import Critical.TransitArcScalarRecentBalance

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
variable {tick : ℕ → ℝ} {i j : ℕ} {F G : ℕ → ℝ → I → ℝ} {f u : ℝ} {k : I}

def MeanColumn (F : I → ℝ) (s N σ : ℝ) :=
  (∀ k, shade s k*(s*|F k|) ≤ Origin.root N^11*σ) ∧
  ‖Match.project F‖ ≤ Origin.root N^14*σ ∧
  ∀ k, s*frequency k ≤ 1 → s*|remainder F k| ≤ Origin.root N^15*σ*(s*frequency k)^2

def MeanSpeed (F G : ℝ → I → ℝ) (N σ t : ℝ) :=
  (∀ k, HasDerivAt (fun z => F z k) (G t k) t) ∧
    LocalForce (G t) (radiusTime t) (σ/Origin.root N^35)

theorem mean_recent (hn : Wide N) (hs : 0 ≤ σ) (hr : r ≤ t) (ht : radiusTime t ≤ 1)
    (hu : u = recent N r t) (hx : Real.exp (r-t) ≤ 1/(H)^2)
    (hm : Monotone tick) (hi : u ∈ Icc (tick i) (tick (i+1)))
    (hj : t ∈ Icc (tick j) (tick (j+1))) (hij : i ≤ j)
    (hf : Ordered.Tiny f N) (hc : ((Finset.Ico i j).card:ℝ) ≤ N^2/8)
    (ha : MeanColumn (F i u) (radiusTime u) N σ)
    (hd : Each tick i j u t (fun l y => MeanSpeed (F l) (G l) N σ y))
    (hk : jumps tick (fun n y => Match.project (F n y)) i j ≤ σ/N)
    (hv : ∀ l ∈ Finset.Ico i j, TurnAt F tick (Real.exp (-f*N/64)*σ) l) (k : I) :
    pay (radiusTime t) k * |offset F k j t| ≤
      σ*(1/(H)^28/4+(H)^14*Real.exp (r-t)) := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : u ≤ t := hu.le.trans (recent_le hn hr)
  have he := disperse_initial hn (pos u).le hs ha.1 ha.2.1 (ha.2.2 k)
  have he₁ := disperse_scaled (F:=remainder (F i u)) (pos u) (earlier_radius hw)
    (show 0 ≤ (H)^15*σ by positivity) he
  have he₂ := turn_total hm hi hj hp.le (recent_time hn hu).2.1 hv k
  have he₃ := he₂.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (by norm_num))).trans
    (recent_fee hn hs hf hc))
  refine (recent_integral (G:=G) (D:=σ/(H)^35) hm hi hj hw hij ht hd k).trans ?_
  refine le_trans (add_le_add (add_le_add ?_ le_rfl) he₃) (recent_balance hn hs hu hx)
  rw [pay,mul_assoc]
  exact he₁

end Critical.Tangent.Cubic.Feed.Scalar
