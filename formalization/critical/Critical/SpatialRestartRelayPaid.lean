import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartGreenRare
import Critical.SpatialRestartRelayClosure
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance relayPaidSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayPaidBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
private theorem image_return (a b : Contact Z₀ β) (z : Z₀)
    (he : a.b.ref.D = b.b.ref.D) (ha : a.a = b.a) (v : State)
    (V U P T : Op) (hV : P = Shot.sandwich a z v V)
    (hU : T = Shot.sandwich b z v U) (x : Ends) :
    Reading.report a.positive P x =
      Green.image a b z T x - Reading.jump a z (V-U) x := by
  rw [hV,hU,Reading.entry_restart a b z he ha v V U x,
    Reading.report_pulse,Reading.carry_entry a b ha,
    Reading.slip_entry,Green.image]
  ring

def RelayRare (X : TangentV) (j : ℕ) (H : ℝ) : Prop :=
  ∀ (hj : j < endIndex), ∀ p : Ends, ∀ ν : Measure Z₀,
    ν ≤ d.pointLaw (j+1) → ν.real Set.univ ≤ Real.exp (-A/80) →
    Bound ν 128 (fun z => Green.image (d.site (j:=j+1) hj) (d.site (j:=j) hj.le)
      z (d.current (j:=j) (k:=j+1) hj.le hj X z) p) (N^(-1/5:ℝ)*H)

theorem relay_paid (hj : j < endIndex) (hp : d.RelayRare X j H)
    (p : Ends) (hh : eLpNorm (d.transferJump hj X p) 128 (d.pointLaw (j+1)) ≤
      ENNReal.ofReal (N^(-1/5:ℝ)*H))
    (ν : Measure Z₀) (hν : ν ≤ d.pointLaw (j+1)) (hsmall : ν.real Set.univ ≤ Real.exp (-A/80)) :
    let a := d.site (j:=j+1) hj
    Capped ν 128 (fun z => Reading.report a.positive (d.current (j:=j+1) (k:=j+1) hj hj X z) p)
      (2*(N^(-1/5:ℝ)*H)) := by
  intro a
  let b := d.site hj.le
  let T := d.current (j:=j) (k:=j+1) hj.le hj X
  let U := d.current (j:=j+1) (k:=j+1) hj hj X
  let F := fun z => Green.image a b z (T z) p
  let G := fun z => Reading.report a.positive (U z) p
  have he (z : Z₀) : G z = F z - d.transferJump hj X p z :=
    image_return a b z (d.site_ref hj) (d.site_pair hj) _
      _ _ _ _ (d.current_eq hj hj X z) (d.current_eq hj.le hj X z) p
  have hF : Bound ν 128 F (N^(-1/5:ℝ)*H) := hp hj p ν hν hsmall
  have hG : AEStronglyMeasurable G ν := by
    have hc : Continuous (fun V : Op => Reading.report a.positive V p) :=
      continuous_const.mul (continuous_const.inner (continuous_id.clm_apply continuous_const))
    exact hc.comp_aestronglyMeasurable ((d.live_measurable hj hj X).mono_measure hν)
  have hc : Bound ν 128 (d.transferJump hj X p) (N^(-1/5:ℝ)*H) := by
    refine ⟨hF.pos,(hF.measured.sub hG).congr (.of_forall fun z => ?_),?_⟩
    · simp only [Pi.sub_apply, he,sub_sub_cancel]
    simp only [Nat.cast_ofNat]
    exact (eLpNorm_mono_measure _ hν).trans hh
  rw [two_mul]
  exact ((hF.sub hc (by decide)).capped).major (.of_forall fun z => (congrArg norm (he z)).le)

end Board
end Gauge
end Critical.Shield.Method.Vary
