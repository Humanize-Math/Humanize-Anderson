import Critical.TangentDuoResult

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoNullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Tangent.Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)


theorem terminal_null {y : ℝ} (hl : l ≤ s.grid.k) (ht : y ∈ s.grid.arc l)
    (hH : 0 ≤ duoScale N σ) :
    d.room.self_of_nhds.DuoProbe hl ht 0 N σ c F := by
  let m₀ := d.motion (Nat.zero_le endIndex) (0:TangentV)
  refine ⟨_,_,_,_,m₀,0,?_⟩
  intro p
  have he : (((h₀).adjustedForm (m₀.response l) 0 hl ht 0) (Cubic.Warm.sample p)).tangent =
      0 := by
    funext z
    have hi₀ : Shot.insertion ((h₀).contact hl ht) z 0 = 0 := by
      ext1 f
      change kineticJet (0:State) (Shot.lift ((h₀).contact hl ht) z f) = 0
      have hh := kineticJet_bound (0:State) (Shot.lift ((h₀).contact hl ht) z f)
      have hv : Trajectory.Body.kinetic (0:State) = 0 := rfl
      rw [hv,norm_zero,mul_zero,zero_mul] at hh
      exact norm_le_zero_iff.mp hh
    by_cases hz : z ∈ (h₀).safe l
    · simp [Room.adjustedForm,Shot.adjustedProbe,Shot.probeRead,hz,Shot.sandwich,hi₀,
        Cubic.Warm.adapted]
    · simp [Room.adjustedForm,Shot.adjustedProbe,Shot.probeRead,hz]
  rw [he]
  have hs := Alarm.Mass.pos y
  have hn := d.fit.positive
  have ha : 0 ≤ Cubic.Warm.reach N * duoScale N σ / radiusTime y ^ 3 := by
    unfold Cubic.Warm.reach
    positivity
  have hh (R : ℝ) : 0 ≤ Cubic.Warm.loss N c F (radiusTime y) R := by
    unfold Cubic.Warm.loss
    positivity
  refine ⟨(Bound.zero (H:=ℂ)).mono (by positivity),fun R _ _ =>
    ((Bound.zero (H:=ℂ)).mono (mul_nonneg ha (hh R))).capped,?_⟩
  intro R _
  refine ⟨0,measurable_const,fun n => MemLp.zero,?_⟩
  rw [sub_zero]
  exact ((Bound.zero (H:=ℂ)).mono (mul_nonneg ha (hh R))).capped
end Board
end Gauge
end Critical.Shield.Method.Vary
