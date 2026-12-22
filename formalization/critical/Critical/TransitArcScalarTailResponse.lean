import Critical.TransitArcScalarTailLate
import Critical.TransitArcScalarTailRotation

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


variable {T A C U z Q : ℝ}

def Bulk (μ : Measure Ω) (V : Channels Ω) (N σ z r T t U : ℝ) : Prop :=
  (∃ L : Coordinates.Kinetic, ‖L‖ ≤ 1 ∧ Tracked μ V N σ z t L) ∧
  radiusTime t*‖Feed.B μ V 0‖ ≤ σ*(U*tailWeight N r T t (mark μ V σ))

theorem tail_response (hn : Wide N) (hs : 0 < σ) (hk : 0 ≤ K) (hu : 0 ≤ U)
    (hy : t ≤ T) (hz : Real.exp (z-t) ≤ 1/N)
    (hb : ‖plain μ V 0 0‖ ≤ K/N)
    (hv : ‖marked μ V 0 0‖ ≤ σ*|mark μ V σ|)
    (h₀ : radiusTime t*‖Z μ V 0‖ ≤ C/N)
    (h₁ : radiusTime t*‖Feed.B μ V 0‖ ≤ tangentSize (H) σ + 4*(Real.exp (t-T)*(U*σ)))
    (hc : ThirdCap μ V N σ z t)
    (hm : t < T-(3/5)*Real.log N → Bulk μ V N σ z r T t A)
    (hq : tailFactor K + 8*C + 8*K*A ≤ Q)
    (hd : 2 + 8*C + 8*K*(1+4*U) ≤ Q) :
    |response μ a t V σ| ≤ Q*(1/N)*(1/N + Real.exp (r-t) + Real.exp ((t-T)/2)) +
      Q/N*|mark μ V σ| := by
  have hp := zero_lt_one.trans_le hn.1
  rcases lt_or_ge t (T-(3/5)*Real.log N) with h|h
  · obtain ⟨⟨L,hl,ht⟩,hm₀⟩ := hm h
    have hh : |base μ V| ≤ K/N := (Complex.abs_re_le_norm _).trans hb
    exact tail_slope hp hs hk hb hv h₀ hm₀ (ht.rotation hn hs hk hh hl hz a r T) hq
  exact tail_slope hp hs hk hb hv h₀ (late_mass hn hs hu hy h h₁ r _)
    (late_rotation hn hs h hz hc a r _) hd

end Critical.Tangent.Cubic.Feed.Scalar
