import Critical.TangentFlowPulseCollector
import Critical.TangentFlowPulseBoard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowPulseRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm



variable {d} in
theorem DirectionMoments.rotated {F c F₀ c₀ : ℝ} {hj : j < endIndex}
    (h : d.DirectionMoments X hj w.2.1.2.1 H c F)
    (hd : Room.Collected W φ m B J R F₀ c₀ N)
    (hF : 1 ≤ F₀) (hn : 100 ≤ Real.log N)
    (hp : w ∈ Plate β J A) (hv : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hQ : PulseRoom W φ m B N) (ha : d.Pulses) :
    d.RotatedMoments X hj w.2.1.2.1 H (min c c₀) (max F F₀) := by
  have hL := d.fit.low
  have hU := d.fit.high
  have hθ := d.fit.power.le
  have hd' : 0 ≤ max F F₀ := zero_le_one.trans (hF.trans (le_max_right _ _))
  have hl := d.pulse_faces hn hj.le
  have hu := d.pulse_faces hn hj
  have hc : min c c₀ ≤ c₀ := min_le_right _ _
  have hf : F₀ ≤ max F F₀ := le_max_right _ _
  have hb : 1 ≤ N := d.fit.positive.le
  let v := forward (r₀) w.2.1.2.1 X
  let r := d.motion (lagged hj) X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  constructor
  · intro l h₁ t h₂ h₃
    have hh := h.1 l h₁ t h₂ h₃
    refine hh.openings hb (min_le_left _ _) (le_max_left _ _) hd' ?_
    intro p
    have he := h₁.2.trans_lt hu.2.2
    exact (hd.whole hL hU d.room hp hv he h₂ (hl.1.trans h₃.1) (h₃.2.trans hu.2.1)
      hθ hc hf (r.response l) a v p).1
  intro l h₁
  have hx := h.2 l h₁
  obtain ⟨ht,ht'⟩ := d.pulse_time hn hj h₁
  have he : l+1 < s.grid.k := (show l+1 ≤ indices (j+1) from h₁.2).trans_lt hu.2.2
  have he' : l < s.grid.k := Nat.lt_of_succ_lt he
  have hh : (h₀).Activation (l+1) (Real.exp (-β*A)) := by
    intro k hk i
    exact (ha hj k (hk.trans_le h₁.2) i).trans (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right d.small s.pos.le,s.pos]))
  refine ⟨hx.1.openings hb (min_le_left _ _) (le_max_left _ _) hd' ?_,
    hx.2.1.openings hb (min_le_left _ _) (le_max_left _ _) hd' ?_,
    hx.2.2.openings hb (min_le_left _ _) (le_max_left _ _) hd' ?_⟩
  · intro p
    exact (hd.whole hL hU d.room hp hv he' (s.grid.arc_right l) ht ht'
      hθ hc hf (r.response l) a v p).1
  · intro p
    exact (hd.whole hL hU d.room hp hv he (s.grid.arc_left (l+1)) ht ht'
      hθ hc hf (r.response (l+1)) a v p).1
  · intro p
    exact hd.jump hL hU d.room hp hv he ((hQ d.fit (h₀)).1 _ he') hh rfl
      (s.grid.arc_right l) (s.grid.arc_left (l+1)) ht ht'
      hθ hc hf (r.response l) (r.response (l+1)) a v p

end Board
end Gauge
end Critical.Shield.Method.Vary


