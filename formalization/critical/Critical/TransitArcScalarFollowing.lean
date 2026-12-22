import Critical.TransitArcScalarMidpoint
import Critical.TransitArcScalarMotionAxis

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

variable {G : ℕ → ℝ → I → ℝ}

def actualAxis (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (σ : ℝ) :=
  unitAxis (fun n t => paired μ (U n t)) σ

structure Following (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (a : RealAxis.HeatSymbol)
    (tick : ℕ → ℝ) (i j : ℕ) (N σ r y : ℝ) : Prop where
  directions : Directions (actualAxis μ U σ) tick i j N r y
  readings : Each tick i j r y (fun n z =>
    Midpoint μ (U n z) N σ r z (actualAxis μ U σ n z))
  small : radiusTime y ≤ 1/N
  tiers : Each tick i j r y (fun n z =>
    Ordered.tiers μ (U n z) (Origin.root N) (1/Real.sqrt N) (duoScale N σ) r z)
  loops : Each tick i j r y (fun n z => Loops μ a z (U n))
  heat : NearHeat a (4*Origin.root N/N)
  even : ∀ t k, coeff a t (-k) = coeff a t k

theorem Following.tracking [IsProbabilityMeasure μ]
    (h : Following μ U a tick a₀ m N σ r y)
    (hc : Comparison μ U tick a₀ m N σ r y f)
    (hf : Each tick a₀ m r y (fun n z => ∀ k, SplitSpeed μ a (U n) N σ r z k)) :
    Each tick a₀ m r y (fun n z =>
      Tracked μ (U n z) N σ r z (actualAxis μ U σ n z)) :=
  hc.motion h.directions h.heat h.even h.small h.tiers h.loops hf h.readings

theorem small_origin (hn : Wide N) (hb : b ≤ H) : b/N ≤ 1/(H)^99 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  rw [div_le_div_iff₀ hp (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (H)^99)).trans_eq (by
    rw [← pow_succ',hundred hp])

end Critical.Tangent.Cubic.Feed.Scalar
