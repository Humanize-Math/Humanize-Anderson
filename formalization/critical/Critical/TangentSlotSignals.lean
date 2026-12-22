import Critical.TangentSlotScaling
import Critical.TangentSlotGuard
import Critical.TangentThermalSlotPrices
import Critical.AnnulusEvenEnvelope
import Critical.SpatialWindowPrevious
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSignalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotSignalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotSignalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

/-- Identities for a common decision matrix. -/
structure DecisionSignals : Prop where
  safe : ∀ {l : ℕ}, l ≤ s.grid.k → (h₀).frozenSafe l = (h₀).safe l
  mask : ∀ {l : ℕ}, l < s.grid.k → ∀ z, (h₀).mask l z = (h₀).frozenMask l z
  vector : ∀ {l : ℕ}, l < s.grid.k → ∀ z v D x,
    (h₀).vectorRate l z v D x = (h₀).frozenVectorRate l z v D x
  state : ∀ {l : ℕ}, l ≤ s.grid.k → ∀ {i : ℕ} (hi : i ≤ endIndex) X z,
    d.frozenState hi X z l = d.state hi X z l

theorem frozen_sensor_same (h : d.DecisionSignals) (hi : i ≤ endIndex) (X : TangentV)
    (hk : k < s.grid.k) : d.frozenSensor hi X k = d.sensor (X:=X) hi k := by
  funext z x
  unfold frozenSensor sensor
  rw [h.vector hk,h.state hk.le]

theorem supplied_scale (hi : i ≤ endIndex) (X : TangentV) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂(ν₀).restrict ((h₀).safe k),
      d.supplied X hi k z = -(scaling w A (r₀) X) • d.state hi X z k := by
  let v := passing w A (r₀) X
  let c := scaling w A (r₀) X
  have hc : c ≠ 0 := (Shot.factor_pos A (r₀) w.2.1.2.1 X).ne'
  have hv : (-c) • v = forward (r₀) w.2.1.2.1 X := by
    unfold v passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc,one_smul]
  have he (T : Op) : (c:ℂ) • T = c • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  filter_upwards [(h₀).tangentJet_eq d.room hk v] with z hz
  change (h₀).tangentJet k z (forward (r₀) w.2.1.2.1 X) - (c:ℂ) • (d.motion hi X).response k z =
    (-c) • ((h₀).jet v s.surface k z + (d.motion hi X).response k z)
  rw [he,←hv,map_smul,hz,smul_add,neg_smul,neg_smul,sub_eq_add_neg]

theorem supplied_sensor (h : d.DecisionSignals) (hi : i ≤ endIndex) (X : TangentV)
    (hk : k < s.grid.k) :
    ∀ᵐ z ∂(ν₀).restrict ((h₀).safe k), ∀ x : UnitTorus,
      ‖(h₀).vectorRate k z (forward (r₀) w.2.1.2.1 X) (d.supplied X hi k z) x‖ =
        d.sensor (X:=X) hi k z x := by
  let v := passing w A (r₀) X
  let c := scaling w A (r₀) X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hv : (-c) • v = forward (r₀) w.2.1.2.1 X := by
    unfold v passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc.ne',one_smul]
  filter_upwards [d.supplied_scale hi X hk.le] with z hz x
  unfold sensor
  rw [h.vector hk,h.vector hk,hz,←hv,(h₀).frozen_vector_scale hk,
    _root_.norm_smul,norm_neg,Real.norm_of_nonneg hc.le]

end Board
end Gauge
end Critical.Shield.Method.Vary

