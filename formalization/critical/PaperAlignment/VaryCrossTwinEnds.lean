import PaperAlignment.VaryCrossTwinSpan

/-! The two readings are taken in the same clock window, including the
first, partially traversed strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart.Walk
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body
open Trajectory (Rules Chart)
open Trajectory.Chart Trajectory.Body.Link LinearFlow Gauge Batch
variable {B J : ℝ} {v : Chart} {d : LocalPlan (v.rate/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R T D κ γ : ℝ} {k j : ℕ} {r : Rules} {p : Walk W m B f b k}
  {q : Plan γ} {e : Method q.setup} {F : ℝ → State → Fast} {x y : ℝ}

theorem twin_clock {β : ℝ} {z : State} {w : Record.Box}
    (hs : Trajectory.Body.Safe β J (Critical.scale j) z)
    (he : w.point j 2 (by norm_num) = record (scale_pos j) z) :
    |Record.Box.clock j w / Critical.scale j - 1| ≤ 2*β/1000 := by
  let a := w.point j 2 (by norm_num)
  change |a.i.y * Real.sqrt a.G.det / Critical.scale j - 1| ≤ _
  dsimp only [a]
  rw [he,clock_eq _ _ hs.toInside,(values _ _ hs.toInside).2.2]
  exact hs.clock

theorem Control.top_ends (h : p.Control J A H r)
    (hx : (p.plan A).Safe x) (hy : (p.plan A).Safe y)
    (hnar : Narrow d.s.β H (f.i.stopLength 1) r) :
    Ends (d.s.β/2) (8*r.accumulated) f.i.last (h.topStamp v d x) (h.topStamp v d y) := by
  refine ends (by linarith only [r.positive]) ?_ ?_
    (twin_clock (h.top_safe hx hnar) (h.topStamp_point v d x))
    (twin_clock (h.top_safe hy hnar) (h.topStamp_point v d y))
  · change matrixCube ((h.topStamp v d x).point f.i.last 2 (by norm_num)).G _
    rw [h.topStamp_point]
    exact h.top_cube hx
  change matrixCube ((h.topStamp v d y).point f.i.last 2 (by norm_num)).G _
  rw [h.topStamp_point]
  exact h.top_cube hy

theorem Control.route_ends (h : p.Control J A H r)
    (hj : k ≤ j) (hl : j < f.i.last) (hx : (p.plan A).Safe x) (hy : (p.plan A).Safe y)
    (hnar : Narrow d.s.β H (Critical.scale j) r) :
    Ends (d.s.β/2) (8*r.accumulated) j (p.routeStamp v d x j) (p.routeStamp v d y j) := by
  have hm : Critical.scale j ≤ 2*Critical.scale j := by linarith only [scale_pos j]
  have hx' := h.route_land hj hl hx
  have hy' := h.route_land hj hl hy
  have hD : 4*r.accumulated/Critical.scale j ≤ 8*r.accumulated/Critical.scale j :=
    div_le_div_of_nonneg_right (by linarith only [r.positive]) (scale_pos j).le
  refine ends (by linarith only [r.positive]) ?_ ?_
    (twin_clock (hnar le_rfl hm h.clock hx'.1 hx'.2) (p.routeStamp_point x j))
    (twin_clock (hnar le_rfl hm h.clock hy'.1 hy'.2) (p.routeStamp_point y j))
  · change matrixCube ((p.routeStamp v d x j).point j 2 (by norm_num)).G _
    rw [p.routeStamp_point]
    exact fun i l => ((h.route_tuned hj hl hx).1 i l).trans hD
  change matrixCube ((p.routeStamp v d y j).point j 2 (by norm_num)).G _
  rw [p.routeStamp_point]
  exact fun i l => ((h.route_tuned hj hl hy).1 i l).trans hD

end Critical.Shield.Method.Vary.MatrixStart.Walk
