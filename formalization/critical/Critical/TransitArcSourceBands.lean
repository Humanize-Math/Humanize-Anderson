import Critical.TransitArcSourceEdge

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open LinearFlow.Meter
variable {J : Coordinates.Kinetic} {Q G D : ℝ}

/-- The two external signs are added before taking the norm. No
pointwise second difference in the internal momentum is required. -/
def Covariances (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (J : Coordinates.Kinetic) (D : ℝ) :=
  ∀ k, Low k → ∀ l, damping (radiusTime t) l *
    ‖gap μ a t V (metricSymbol J k) k l + gap μ a t V (metricSymbol J k) (-k) l‖ ≤
      D * weight (radiusTime t) l

theorem Series.projected (h : Series μ a t V) (ht : radiusTime t ≤ 1) (hd : 0 ≤ D)
    (hm : Means μ t V J Q G) (hc : Covariances μ a t V J D) :
    ‖Match.project (force μ a t V) - (speedAt μ a t V).re • J‖ ≤
      128*Stay.traceMass*D + 2*edgePrice (radiusTime t) Q G ‖J‖ := by
  apply project_change
  intro k hk
  have he := hm.edge_bound ht hk.neg a
  rw [symbol_even] at he
  exact h.even_change hd (hm.edge_bound ht hk a) he (hc k hk)

theorem series_of_active [IsFiniteMeasure μ] {U M : Ω → UnitTorusOperator} {v : Trajectory.Body}
    {E : Set Ω} (h : Active a t U) (he : MeasurableSet E) (hi : Integrable M (μ.restrict E))
    (hb : Balanced μ (readings a U v E M t)) : Series μ a t (readings a U v E M t) :=
  ⟨(zero_of_active h he hi hb).series,h.sources he hi hb⟩

end Critical.Tangent.Cubic.Feed
