import Critical.TangentThermalStable
import Critical.TangentThermalDelivery
import Critical.TangentThermalStripCost
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalCalibrateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Tangent.Even
local notation "Op" => UnitTorusOperator

variable {i l : ℕ} {c γ : ℝ}

theorem supplied_level (hi : i ≤ endIndex) (X : TangentV) :
    d.supplied X hi (indices i) = d.force hi hi X := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have he (T : Op) : (c:ℂ) • T = c • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  funext z
  simp only [supplied, Room.correctedJet]
  rw [he]
  rfl

theorem supplied_align (hi : i ≤ endIndex) (X : TangentV) (h : Regime C N θ)
    (hl : l ≤ s.grid.k) (hil : indices i ≤ l)
    (hf : Room.Strip (s:=s) (indices i) l) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe l → ∀ x : UnitTorus, (h₀).Quiet l 1 x z →
      ∀ f : UnitTorusDomain, Screen.Supported f (testing (Room.saved (s:=s) l) x) →
        (d.supplied X hi l z - d.force hi hi X z) (f:UnitTorusL2) = 0 := by
  rw [←d.supplied_level]
  let r := d.motion hi X
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let v := forward (r₀) w.2.1.2.1 X
  refine Room.saved_jet (h:=h₀) hil hf r.response c v ?_
  intro k hk hk'
  have hoff : r.off (k+1) := by
    refine (d.motion_off hi X _).mpr ?_
    exact fun j hj => Nat.lt_succ_of_le ((d.level_le hi hj.le h).trans hk)
  exact r.aligned c d.room (hk'.trans_le hl) (by linarith only [s.large]) hoff v

variable {d}
theorem Scalable.supplied (h : d.Scalable X H c)
    (hi : i ≤ endIndex) (hl : l ≤ s.grid.k) :
    Capped ν₀ 8 (d.supplied X hi l) (2*(Real.exp (c*A)*H)) := by
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  obtain ⟨Y,hY,hy⟩ := (h.2.1 l hl).sub (h.2.2 hi l hl) (by decide)
  rw [two_mul]
  refine ⟨Y,hY.limit (by decide),?_⟩
  have he (T : Op) : (a:ℂ) • T = a • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  filter_upwards [hy] with z hz
  simp only [Board.supplied, Room.correctedJet]
  rw [he]
  exact hz

end Board
end Gauge
end Critical.Shield.Method.Vary
