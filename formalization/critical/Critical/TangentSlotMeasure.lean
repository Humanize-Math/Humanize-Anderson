import Critical.TangentSlotSignals
import Critical.TangentSlotFee
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotMeasureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotMeasureSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotMeasureBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {E : Set (ℕ → Ω)} {L' : ℝ}

theorem gate_from_guard (h : d.DecisionSignals) (hi : i ≤ endIndex) (X : TangentV)
    (hk : k < s.grid.k) (hl : l ≤ endIndex) (hs : d.SafeCost)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A)))
    (hH : 0 ≤ H) (hy : d.Scalable X H (historyExponent m+60))
    (hF : Guard (d.frozenPointLaw l) ((h₀).frozen_touch k) (d.frozenSensor hi X k) L)
    (he : E ⊆ (h₀).safe k) (hL : L+H ≤ L') (x : UnitTorus) (R : ℝ) :
    d.GateVector X hi E k x R L' := by
  let T := (crudePrice m + 2)*A/128
  have ht : (ν₀).real ((h₀).safe (level s N θ l))ᶜ ≤ Real.exp (-128*T) :=
    (hs _ hl).trans_eq (congrArg Real.exp (by unfold T; ring))
  have hl' : level s N θ l ≤ s.grid.k := (s.scheduled d.fit d.small hl).bound
  rw [frozenPointLaw,h.safe hl',d.frozen_sensor_same h hi X hk] at hF
  obtain ⟨Y,hY,_,hu⟩ := d.sensor_envelope (X:=X) hi hk hp (by decide : (128:ℕ) ≠ 0) hy hm ha
  obtain ⟨V,hV,hv,hb,hc,hd⟩ := extend_guard hF hY hu ((h₀).safe_meas hl') ht
  have hw : Real.exp ((historyExponent m + 60 + 10)*A)*H*Real.exp (-(7*T)) ≤ H := by
    rw [mul_right_comm,←Real.exp_add]
    refine mul_le_of_le_one_left hH (Real.exp_le_one_iff.mpr ?_)
    unfold T
    have hu := mul_le_mul_of_nonneg_right (crudePrice_history m) s.pos.le
    have hz := mul_nonneg (historyExponent_nonneg m) s.pos.le
    linarith only [hu,hz,s.pos]
  have hlim := (add_le_add_left hw L).trans hL
  have hν : (ν₀).restrict E ≤ (ν₀).restrict ((h₀).safe k) :=
    Measure.restrict_mono he le_rfl
  refine ⟨(hc x).pos.trans hlim,V,hV,hv,hb,?_,?_⟩
  · intro y
    simpa using (((hc y).mono hlim).mono_measure hν).upper
  filter_upwards [ae_mono hν hd,ae_mono hν (d.supplied_sensor h hi X hk)] with z hz hs a _ hm u hu
  rw [hs]
  exact hz u ((h₀).frozen_touched k z a u (by rwa [←h.mask hk]) hu)

end Board
end Gauge
end Critical.Shield.Method.Vary

