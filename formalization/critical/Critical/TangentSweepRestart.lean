import Critical.TangentSweepNormal
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepRestartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]



open Shot.Sparse Alarm.Thermal
variable {k : ℕ}

set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 24000
set_option maxHeartbeats 68000

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem sweep_replay (a b : Contact (ℕ → Ω) β)
    (z : ℕ → Ω) (T U V W : Op) (f g : H₀) (e : State)
    (hT : T = Shot.sandwich a z e V) (hU : U = Shot.sandwich b z e W)
    (he : a.b.ref.D = b.b.ref.D) :
    ((a.base^2:ℝ):ℂ)*⟪f,T g⟫_ℂ =
      ((b.base^2:ℝ):ℂ)*⟪Shot.returned a b z f,U (Shot.returned a b z g)⟫_ℂ -
      ⟪a.G z f,(V-W) (a.G z g)⟫_ℂ := by
  rw [hT,hU]
  exact Shot.restart a b z he e V W f g

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem sweep_ref (hk : k ≤ endIndex) (hi : i ≤ endIndex) :
    (d.site hk).b.ref.D = (d.site hi).b.ref.D := by
  have h : (d.site hk).a = (d.site hi).a := by unfold site Room.contact; rfl
  exact (d.site hk).principal.trans ((congrArg RealAxis.HeatSymbol.D h).trans (d.site hi).principal.symm)

theorem sweep_restart (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ endIndex)
    (p : Ends) (z : ℕ → Ω) :
    let a := d.site hk
    let u := sweepLog A (rtime k)
    let c₀ := sweepBase A a
    physicalHeatSmoothedKernel (fineTime_pos s (rtime k)) (d.current hk hk X z) p =
      (((⌊A⌋₊:ℝ)^8:ℝ):ℂ)*(d.sweepMark hi X a u c₀ p z -
        sweepChange a u c₀ (d.force hi hi X) (d.force hk hk X) p z) := by
  intro a u c₀
  let b := d.site hi
  let v := forward (r₀) w.2.1.2.1 X
  have hn := s.rolling_good.2.1.1
  have hm := sweep_normal (A:=A) (t:=sweepLog A (rtime k)) (τ:=Shot.Sparse.fineTime A (rtime k)) hn (sweep_fine (A:=A) (t:=rtime k) hn) (fineTime_pos s (rtime k)) a
    (d.current hk hk X z) p
  have hr := congrArg (fun y : ℂ => (((⌊A⌋₊:ℝ)^8:ℝ):ℂ)*y)
      (sweep_replay a b z (d.current hk hk X z) (d.current hi hi X z)
        (d.force hk hk X z) (d.force hi hi X z) (warmPulse u c₀ p.1) (warmPulse u c₀ p.2) v.2.1
        (d.current_eq hk hk X z) (d.current_eq hi hi X z) (d.sweep_ref hk hi))
  unfold sweepMark cross sweepChange
  exact hm.trans hr

end Board
end Gauge
end Critical.Shield.Method.Vary
