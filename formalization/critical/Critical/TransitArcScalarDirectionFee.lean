import Critical.TransitArcScalarMeanSlice
import Critical.TransitArcScalarTracked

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


open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}
variable {Q : ℕ → ℝ → Coordinates.Kinetic}

structure Directions (Q : ℕ → ℝ → Coordinates.Kinetic) (tick : ℕ → ℝ)
    (a₀ m : ℕ) (N r y : ℝ) : Prop where
  small : Each tick a₀ m r y (fun n t => ‖Q n t‖ ≤ 1)
  rate : Each tick a₀ m r y (fun n t => ∃ D, HasDerivAt (Q n) D t ∧ ‖D‖ ≤ 1/Origin.root N^35)
  changes : jumps tick Q a₀ m ≤ 1/N

def directionFee (Q : ℕ → ℝ → Coordinates.Kinetic) (tick : ℕ → ℝ)
    (N σ f : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-f*N/64)+256/N^9)*σ + (σ/Origin.root N^197)*‖Q (n+1) (tick (n+1))-Q n (tick (n+1))‖

theorem Directions.fees (h : Directions Q tick a₀ m N r y)
    (hn : Wide N) (hs : 0 < σ) (hf : Ordered.Tiny f N)
    (hc : ((Finset.Ico a₀ m).card:ℝ) ≤ N^2/8) :
    ∑ n ∈ Finset.Ico a₀ m, directionFee Q tick N σ f n ≤ (σ/(H)^111)*(1/N) := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hk := zero_lt_one.trans_le hh
  unfold directionFee
  rw [Finset.sum_add_distrib]
  conv_lhs => rhs; rw [← Finset.mul_sum]
  refine (add_le_add (third_fees hn hs hf hc (by decide : 112 ≤ 122))
    (mul_le_mul_of_nonneg_left h.changes (by positivity : 0 ≤ σ/(H)^197))).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have he : σ/(H)^197 ≤ σ/(H)^112 :=
    div_le_div_of_nonneg_left hs.le (by positivity) (pow_le_pow_right₀ hh (by decide))
  refine (add_le_add le_rfl he).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (by linarith only [hn.2.1] : 2 ≤ H)
    (by positivity : 0 ≤ σ/(H)^112)).trans_eq ?_
  field_simp
  ring

theorem Directions.follow (h : Directions Q tick a₀ m N r y) (k : I)
    {F : ℕ → ℝ → ℂ} (hn : Wide N) (hs : 0 < σ) (hf : Ordered.Tiny f N)
    (hc : ((Finset.Ico a₀ m).card:ℝ) ≤ N^2/8)
    (hm : Monotone tick) (hi : r ∈ Icc (tick a₀) (tick (a₀+1)))
    (hd : Each tick a₀ m r y (fun j t => Speed (F j) N σ r t k 111))
    (h₀ : ‖F a₀ r‖ ≤ σ/(H)^111*weight (radiusTime r) k)
    (hj : WeightChanges F tick a₀ m (directionFee Q tick N σ f) k) :
    Each tick a₀ m r y (fun j t => ‖F j t‖ ≤ σ*(4*cornerCost N r t 111*weight (radiusTime t) k)) := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have ha (t : ℝ) :
      σ*(cornerCost N r t 111*weight (radiusTime t) k) =
        (σ/(H)^111*(1/N)+σ/(H)^111*Real.exp (r-t))*weight (radiusTime t) k := by
    unfold cornerCost;ring
  have hl := track k (F:=F) (by positivity : 0 < σ/(H)^111*(1/N))
    (by positivity : 0 ≤ σ/(H)^111) hm hi (fun j hj t ht hu => (hd j hj t ht hu).1) (by
      intro j hj t ht ht'
      rw [← ha]
      exact (hd j hj t ht ht').2) h₀ hj (h.fees hn hs hf hc)
  intro j hj t ht ht'
  refine (hl j hj t ht ht').trans_eq ?_
  unfold cap Ordered.grow cornerCost
  ring

end Critical.Tangent.Cubic.Feed.Scalar
