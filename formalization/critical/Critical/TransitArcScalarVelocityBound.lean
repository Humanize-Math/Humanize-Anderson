import Critical.TransitArcScalarProductCost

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


theorem scalar_velocity (hn : Wide N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1) (hu : Size μ V N σ)
    (ht : ThirdCap μ V N σ r t) (h : Products μ a V t σ L (residual N r t/8)) :
    |growth μ a t V| ≤ cornerCost N r t 91 ∧
    |response μ a t V σ| ≤ cornerCost N r t 17 := by
  obtain ⟨hb,hv⟩ := h.costs hn hl hu
  obtain ⟨hg,hx⟩ := ht.rotations hn hs a
  constructor
  · rw [growth,Complex.add_re]
    exact (abs_add_le _ _).trans ((add_le_add hg hb).trans
      (corner_combine hn (by decide) r t))
  rw [response,Complex.add_re,add_div]
  exact (abs_add_le _ _).trans ((add_le_add hx hv).trans (corner_combine hn (by decide) r t))

end Critical.Tangent.Cubic.Feed.Scalar
