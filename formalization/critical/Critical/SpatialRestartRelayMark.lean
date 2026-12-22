import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.TangentSlotPulseLens
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayMarkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relayMarkSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayMarkBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem abstract_restart (a b : Contact Z₀ β) (z : Z₀)
    (he : a.b.ref.D = b.b.ref.D) (v : State) (V U P T L : Op)
    (hV : P = Shot.sandwich a z v V)
    (hU : T = Shot.sandwich b z v U) (hL : L = V) (x y : H₀) :
    (((a.base^2:ℝ):ℂ)*⟪x,P y⟫_ℂ) =
      (((b.base^2:ℝ):ℂ)*⟪returned a b z x,T (returned a b z y)⟫_ℂ) -
      ⟪a.G z x,(L-U) (a.G z y)⟫_ℂ := by
  rw [hV,hU,hL]
  exact Shot.restart a b z he v V U x y

set_option maxHeartbeats 60000 in
theorem relay_regroup (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hj : j ≤ endIndex) (X : TangentV) (p : Ends) (z : Z₀) :
    let a := d.site hk
    let b := d.site hi
    let f := fun x z => returned a b z (normalPulse a x)
    (((a.base^2:ℝ):ℂ)*⟪normalPulse a p.1,d.current hk hj X z (normalPulse a p.2)⟫_ℂ) =
      d.traceEntry hi hj X (f p.1) (f p.2) z -
      pulseChange a (d.force hi hj X) (d.supplied X hj (indices k)) p z := by
  intro a b f
  have h₀₀ : a.a = b.a := by unfold a b site Room.contact; rfl
  have he : a.b.ref.D = b.b.ref.D :=
    a.principal.trans ((congrArg RealAxis.HeatSymbol.D h₀₀).trans b.principal.symm)
  dsimp only [traceEntry,pulseChange,f]
  exact abstract_restart a b z he (forward (r₀) w.2.1.2.1 X).2.1
    (d.force hk hj X z) (d.force hi hj X z) (d.current hk hj X z)
    (d.current hi hj X z) (d.supplied X hj (indices k) z)
    (d.current_eq hk hj X z) (d.current_eq hi hj X z)
    (congrFun (d.live_supplied hk hj X) z) (normalPulse a p.1) (normalPulse a p.2)

end Board
end Gauge
end Critical.Shield.Method.Vary
