import Critical.TransitArcScalarMassBulk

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

structure Integrated (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (a : RealAxis.HeatSymbol)
    (tick : ℕ → ℝ) (i j : ℕ) (N σ r y : ℝ) : Prop
    extends Following μ U a tick i j N σ r y where
  tracked : Each tick i j r y (fun n z =>
    Tracked μ (U n z) N σ r z (actualAxis μ U σ n z))
  mass : Each tick i j r y (fun n z =>
    BackwardMass μ (U n z) N σ r y z (actualAxis μ U σ n z))

end Critical.Tangent.Cubic.Feed.Scalar
