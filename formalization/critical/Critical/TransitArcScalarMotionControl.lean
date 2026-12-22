import Critical.TransitArcScalarMotionTurns
import Critical.TransitArcScalarMotionSpeed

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

theorem Comparison.moving (h : Comparison μ U tick a₀ m N σ r y f) (hq : Directions Q tick a₀ m N r y)
    (hd : Each tick a₀ m r y (fun n t => MotionSpeed μ (U n) N σ r t (Q n))) :
    Each tick a₀ m r y (fun n t => Tracked μ (U n t) N σ r t (Q n t)) := by
  have hh := h.size a₀ ⟨le_rfl,h.index⟩ r h.first ⟨le_rfl,h.order⟩
  have hL := hq.small a₀ ⟨le_rfl,h.index⟩ r h.first ⟨le_rfl,h.order⟩
  intro j hj t ht hu k
  obtain ⟨h₁,h₂⟩ := template_initial h.wide h.positive (pos r) hL hh.1 hh.2 h.plain h.marked k
  obtain ⟨h₃,_⟩ := h.turns hL k
  have hp := follow k (F:=fun n z => plainRemainder μ (U n z) z k)
    h.wide zero_lt_one h.tiny h.count (by decide : 121 ≤ 122) h.mono h.first
    (fun n hn z hz he => (hd n hn z hz he k).1.1)
    (fun n hn z hz he => (hd n hn z hz he k).1.2) h₁ h₃
  have hplain : Each tick a₀ m r y (fun n z => ‖plainRemainder μ (U n z) z k‖ ≤
      4*cornerCost N r z 121*weight (radiusTime z) k) := by
    intro n hn z hz he
    simpa only [one_mul] using hp n hn z hz he
  exact ⟨hplain j hj t ht hu,hq.follow k
    (F:=fun n z => markedRemainder μ (U n z) σ z (Q n z) k)
    h.wide h.positive h.tiny h.count h.mono h.first
    (fun n hn z hz he => (hd n hn z hz he k).2 (hplain n hn z hz he))
    h₂ (hq.turns h k) j hj t ht hu⟩

end Critical.Tangent.Cubic.Feed.Scalar
