import Critical.TangentFlowSpacePairRange
import Critical.TangentFlowSpacePairCosts
import Critical.TangentFlowSpaceCalibrated

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpacePairReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The adjoining cells are tested with a single Gaussian direction frozen
    at the start of the annulus. -/
def adjustedChange {i : ℕ} (hi : i ≤ endIndex) (X : TangentV) {l : ℕ} (hj : l < s.grid.k)
    (g H c d' : ℝ) : Prop :=
  let v := forward (r₀) w.2.1.2.1 X
  let r := d.motion hi X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  let t := s.grid.logPoint (l+1)
  let U := (h₀).heatedForm hj.le (s.grid.arc_right l) v
  let V := (h₀).heatedForm hj (s.grid.arc_left (l+1)) v
  let U' := (h₀).adjustedForm (r.response l) a hj.le (s.grid.arc_right l) v
  let V' := (h₀).adjustedForm (r.response (l+1)) a hj (s.grid.arc_left (l+1)) v
  Openings W U' N θ c d' (radiusTime t) g H (Cubic.Warm.reach N) ∧
  Openings W V' N θ c d' (radiusTime t) g H (Cubic.Warm.reach N) ∧
  Openings W (rotatedSwitch ((h₀).safe (l+1)) U V U' V') N θ c d' (radiusTime t)
    g H (insertionRate N*g^2)

theorem adjusted_switch {i l : ℕ} {hi : i ≤ endIndex} {hj : l < s.grid.k}
    {c F : ℝ} (hd : d.Parallel) (hx : Reachable q N B θ c F)
    (p : d.adjustedChange hi X hj g H c F) (hg : 0 ≤ g) (hu : g ≤ 1) (hh : 0 ≤ H)
    (hn : 1 ≤ Cubic.allowanceScale N) :
    let v := forward (r₀) w.2.1.2.1 X
    (h₀).spatialPrice hj v g H (grading N) ∧
      (h₀).measurePrice hj v (grading N*(Cubic.allowanceScale N*g*H)/8000514) := by
  intro v
  let r := d.motion hi X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  obtain ⟨_,hk⟩ := d.accepted_slice hx hj.le (s.grid.arc_right l)
  obtain ⟨ha,hb,hc⟩ := p
  obtain ⟨he,hf⟩ := (hk.changed ha hb hc hg hu hh).costs hg hu hh hn
  have h₁ := (h₀).form_calibrated (r.response l) a d.room hj.le (s.grid.arc_right l) v
  have h₂ := (h₀).form_calibrated (r.response (l+1)) a d.room hj (s.grid.arc_left (l+1)) v
  obtain ⟨hp,hq⟩ := Cubic.Warm.simultaneous
    (by intro G D C hG hD; exact hd hi X hj hG hD) h₁ h₂ ((h₀).safe_meas hj) he
  exact ⟨hp,hq.trans_le hf⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
