import PaperAlignment.VaryEndpointRouteTop
import PaperAlignment.VaryEndpointRouteStamp

/-! The true first dyadic cut, represented with its measured coordinate. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteVertexFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


open Trajectory (Chart)
open Trajectory.Chart
variable {v : Chart} {d : LocalPlan (v.rate/2)} {s : Plan d.s.β} {m : Method s.setup}
  {j : ℕ} {z : ℝ}


namespace Walk
variable {p : Walk W m B f b k}

def Control.topBox (h : p.Control J A H r) (z : ℝ) : Record.Box :=
  (Record.Box.represent (by norm_num : (0:ℝ) ≤ 2) (record (scale_pos f.i.last) (h.topState z))
    0 (by norm_num : |(0:ℝ)| ≤ 0)).choose

def Control.topStamp (v : Chart) (d : LocalPlan (v.rate/2)) {s : Plan d.s.β} {m : Method s.setup}
    {p : Walk W m B f b k} (h : p.Control J A H r) (z : ℝ) : Record.Box :=
  let w := h.topBox z
  w.writeValue (d.s.absolute f.i.last s.δ) (v.marker φ W d B s m f.i.last w)

theorem Control.topStamp_point (v : Chart) (d : LocalPlan (v.rate/2)) {s : Plan d.s.β} {m : Method s.setup}
    {p : Walk W m B f b k} (h : p.Control J A H r) (z : ℝ) :
    (h.topStamp v d z).point f.i.last 2 (by norm_num) = record (scale_pos f.i.last) (h.topState z) :=
  (Record.Box.represent (by norm_num : (0:ℝ) ≤ 2) (record (scale_pos f.i.last) (h.topState z))
    0 (by norm_num : |(0:ℝ)| ≤ 0)).choose_spec.1

theorem Control.topStamp_mark (h : p.Control J A H r) (hL : v.L = 2)
    (hx : Trajectory.Body.Safe d.s.β J (Critical.scale f.i.last) (h.topState z))
    (hn : 1/Real.sqrt (Critical.scale f.i.last) ≤ d.s.β/256)
    (w : Gauge W φ m B (Critical.scale f.i.last)) :
    w.canonical.mark (h.topState z) =
      v.localMean φ W d B s m f.i.last (h.topStamp v d z) := by
  have he : w.canonical.Agrees (v.radialChoice d B s) := w.standard_canonical.agrees hL
  have hm := Gauge.mark_physical v d (v.radialChoice d B s) w.canonical hL hn hx (he _)
  unfold Chart.localMean Chart.point
  cases v with
  | mk L hL' M plan recs val rate massRate η =>
    dsimp only at hL
    subst L
    rw [h.topStamp_point]
    exact hm

end Walk
end Critical.Shield.Method.Vary.MatrixStart
