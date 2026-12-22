import PaperAlignment.SuppLarge
import PaperAlignment.EarlierRestart

/-! Simultaneous comparison of an entire interval of the near annular motions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ



open Alarm.OffBall



variable {i l : ℕ}

def annularEntry (e : s.Shot t) (i k : ℕ) (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  ∑ j ∈ Finset.Ico i k, Reading.report (d.point e).positive (d.pointMotion e j X z) x

theorem annularEntry_eq (e : s.Shot t) (hi : i ≤ k) (hk : k ≤ endIndex)
    (X : TangentV) (x : PT) :
    d.annularEntry e i k X x =ᵐ[ν₀] fun z =>
      d.rowEntry hk X e.bound e.arc x z - d.rowEntry (hi.trans hk) X e.bound e.arc x z := by
  filter_upwards [d.point_entries e X] with z hz
  rw [rowEntry,rowEntry,d.runningRow_block,d.runningRow_block]
  change d.annularEntry e i k X x z =
    Reading.report (d.point e).positive (d.pointRow e hk X z) x -
    Reading.report (d.point e).positive (d.pointRow e (hi.trans hk) X z) x
  rw [hz i k hi hk x,add_sub_cancel_left]
  rfl

theorem annularEntry_bound (e : s.Shot t) (hi : i ≤ k) (hk : k ≤ endIndex)
    (X : TangentV) (x : PT) {p : ℕ} (hp : p ≠ 0) {E : Set (ℕ → Ω)}
    {C : ℝ} {Y Z : (ℕ → Ω) → ℂ}
    (hv : Bound ((ν₀).restrict E) p (fun z => d.rowEntry hk X e.bound e.arc x z - Y z) C)
    (hu : Bound ((ν₀).restrict E) p (fun z => d.rowEntry (hi.trans hk) X e.bound e.arc x z - Z z) C) :
    Bound ((ν₀).restrict E) p (fun z => d.annularEntry e i k X x z - (Y z-Z z)) (2*C) := by
  have hh := hv.sub hu hp
  rw [←two_mul] at hh
  have he : (fun z => d.rowEntry hk X e.bound e.arc x z - Y z -
        (d.rowEntry (hi.trans hk) X e.bound e.arc x z - Z z)) =ᵐ[(ν₀).restrict E]
      (fun z => d.annularEntry e i k X x z - (Y z-Z z)) := by
    filter_upwards [ae_restrict_of_ae (d.annularEntry_eq e hi hk X x)] with z hz
    rw [hz]
    abel
  exact ⟨hh.pos,hh.measured.congr he,(eLpNorm_congr_ae he.symm).trans_le hh.upper⟩

end Board
end Gauge
end Critical.Shield.Method.Vary