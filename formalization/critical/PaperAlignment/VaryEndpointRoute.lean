import PaperAlignment.VaryEndpointMeterSurvival
import Critical.TransitReading

/-! A single array of records built from one controlled path at every cutoff.
The same records will be used to compare both adjacent scales. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


def RouteApprox {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (x : ℕ → VaryEndpoint.Frame) (c : ℕ → ℝ) (Z : ℕ → ℕ → Record.Box)
    (α : ℝ) (r : Rules) (D : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let p := (Z n j).point j 2 (by norm_num)
    Tuned r (atOrigin (x n)) (Critical.scale j) p ∧
      dist (lawHomeo.symm ((x n).law φ W (c n))) (coarse φ W j (Z n j)) ≤
        D*Real.exp (-α*Critical.scale j)

namespace Walk

variable (p : Walk W m B f b k)

def routeState (z : ℝ) (j : ℕ) : State :=
  p.state (f.i.last-j+1) z

def routePoint (z : ℝ) (j : ℕ) : Record.Point (Critical.scale j) 2 :=
  record (scale_pos j) (p.routeState z j)

def routeBox (z : ℝ) (j : ℕ) : Record.Box :=
  (Record.Box.represent (by norm_num : (0:ℝ) ≤ 2) (p.routePoint z j)
    0 (by norm_num : |(0:ℝ)| ≤ 0)).choose

theorem routeBox_point (z : ℝ) (j : ℕ) :
    (p.routeBox z j).point j 2 (by norm_num) = p.routePoint z j :=
  (Record.Box.represent (by norm_num : (0:ℝ) ≤ 2) (p.routePoint z j)
    0 (by norm_num : |(0:ℝ)| ≤ 0)).choose_spec.1

theorem routePoint_law {j : ℕ} (hj : j < f.i.last) (z : ℝ) :
    (p.routePoint z j).law φ W = p.vertex z j := by
  rw [Walk.vertex,if_pos hj,Batch.dyadic_index hj,stateLaw,dif_pos (scale_pos j),copied_law]
  rfl

variable {p} (h : p.Control J A H r)
include h

theorem Control.route_land {j : ℕ} (hj : k ≤ j) (hl : j < f.i.last)
    {z : ℝ} (hz : (p.plan A).Safe z) :
    Balanced (atOrigin f) r.accumulated r.δ (Critical.scale j) (Critical.scale j) (p.routeState z j) ∧
    Trajectory.Body.Safe β J (Critical.scale j) (p.routeState z j) := by
  let n := f.i.last-j
  have hn : n < f.i.last+1-k := by unfold n; omega
  have he : f.i.stopLength (n+1) = Critical.scale j := Batch.dyadic_index hl
  have hs := h.stem (Nat.le_of_lt hn) hz.1 (fun i hi => hz.2 i (hi.trans (Nat.le_of_lt hn)))
  obtain ⟨hb,hx,_⟩ := h.land hn hs
  rw [he] at hb hx
  exact ⟨hb,hx⟩

theorem Control.route_tuned {j : ℕ} (hj : k ≤ j) (hl : j < f.i.last)
    {z : ℝ} (hz : (p.plan A).Safe z) :
    Tuned r (atOrigin f) (Critical.scale j) (p.routePoint z j) := by
  obtain ⟨hb,hx⟩ := h.route_land hj hl hz
  exact record_tuned (scale_pos j) hb hx.toInside

end Walk
end Critical.Shield.Method.Vary.MatrixStart
