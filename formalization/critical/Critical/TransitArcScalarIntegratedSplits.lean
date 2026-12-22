import Critical.SpatialRestartTiltMassProducts
import Critical.TransitArcScalarIntegrated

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

variable {j : ℕ} {u : ℝ}

theorem Integrated.splits [IsProbabilityMeasure μ]
    (h : Integrated μ U a tick a₀ m N σ r y)
    (hn : Wide N) (hs : 0 < σ) (hj : j ≤ m) (hu : u ≤ y-Real.log N) :
    Each tick a₀ j r u (fun n t => Splits μ a (U n t) t σ (actualAxis μ U σ n t)
      (residual N r t/8)) := by
  intro n hn' t ht hv
  have hp := Real.log_nonneg hn.1
  have hx : n ∈ Icc a₀ m := ⟨hn'.1,hn'.2.trans hj⟩
  have hy : t ∈ Icc r y := ⟨hv.1,(hv.2.trans hu).trans (sub_le_self y hp)⟩
  have hl := h.directions.small n hx t ht hy
  have hm := h.readings n hx t ht hy
  have hu' := (earlier_radius hy.2).trans h.small
  obtain ⟨hb,hv'⟩ := hm.size hn hs (h.tiers n hx t ht hy)
  obtain ⟨h₀,h₁⟩ := (h.mass n hx t ht hy).interior hn (hv.2.trans hu)
  have he := Drift.products hn hs hl hu' hm.pairs.1 hb hv' h₀ h₁ a
  exact ((h.tracked n hx t ht hy).triples hn).splits hn hs hl h.heat hb
    (hv'.trans (cheaper hn (by decide))) he

end Critical.Tangent.Cubic.Feed.Scalar
