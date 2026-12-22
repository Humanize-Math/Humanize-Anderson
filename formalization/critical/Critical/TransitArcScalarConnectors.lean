import Critical.TransitArcScalarHeatPoint
import Critical.TransitArcLoopMean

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


open Warm (leg shade shade_pos shade_weight)

theorem heat_shade (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k‖ ≤ 2*s*shade s k := by
  intro s
  rw [shade,sq]
  exact Warm.paid_leg a t k

theorem heat_linear (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :
    ‖coeff a t k‖ ≤ 2*radiusTime t :=
  (heat_shade a t k).trans (mul_le_of_le_one_right (mul_nonneg zero_le_two (pos t).le)
    (Warm.shade_le (pos t).le k))

theorem heat_double (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k‖ ≤ 2*weight s k*(shade s k*shade s k) ∧
    ‖coeff a t 0‖ ≤ 2*weight s k*(1*shade s k) := by
  intro s
  have hc := mul_le_mul_of_nonneg_left (shade_weight (pos t).le k) zero_le_two
  constructor
  · exact (heat_shade a t k).trans ((mul_le_mul_of_nonneg_right hc (shade_pos s k).le).trans_eq
      (by unfold s;ring))
  exact (heat_linear a t 0).trans (hc.trans_eq (by unfold s;ring))

theorem NearHeat.delta (hn : Wide N) (h : NearHeat a (4*(H)/N)) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k - main s k‖ ≤ s*(1/(H)^98) ∧
    ∀ L : Coordinates.Kinetic, ‖L‖ ≤ 1 →
      ‖coeff a t k - main s k‖ * |metricSymbol L k| ≤ 1/(H)^98 := by
  intro s
  have hs : 0 < s := pos t
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hh := h.point hn t k
  constructor
  · exact (le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right (by positivity : 0 ≤ 4*(s*frequency k)))).trans hh
  intro L hl
  have he : |metricSymbol L k| ≤ 4*frequency k := by
    refine (LinearFlow.Meter.symbol_cost L k).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hl hf]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left he hs.le)
    (show s*(4*frequency k) ≤ 1+4*(s*frequency k) by linarith)) (norm_nonneg _)).trans hh

theorem NearHeat.double (hn : Wide N) (h : NearHeat a (4*(H)/N)) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k - main s k‖ ≤ weight s k*(1/(H)^98) ∧
    ‖coeff a t 0 - main s 0‖ ≤ weight s k*(1/(H)^98) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw := mul_le_mul_of_nonneg_right (warm_small (pos t).le k)
    (by positivity : 0 ≤ 1/(H)^98)
  exact ⟨(h.delta hn t k).1.trans hw,(h.delta hn t 0).1.trans hw⟩

end Critical.Tangent.Cubic.Feed.Scalar
