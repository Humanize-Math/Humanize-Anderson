import Critical.AnnulusFreeExpenses
import Critical.AnnulusFreeEntry
import Critical.AnnulusFreePoint
import Critical.PivotJump

/-! A microscopic row expansion and the two pairs of column moment tests
produce the physical free term and Green term used in a block. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFreeChecksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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

open TwoLoop.Return.Difference
open scoped ENNReal
local notation "PT" => UnitTorus × UnitTorus

variable {g H : ℝ} {X : TangentV}

def KernelAffordable (β N θ C : ℝ) : Prop :=
  FreeRoom N θ C ∧ GreenSum.Room N θ (GreenSum.roomCost β)

theorem kernel_affordable (β : ℝ) (ht : 0 < θ) (hu : θ ≤ 1/400000) (hc : 0 < C) :
    ∀ᶠ N in atTop, KernelAffordable β N θ C :=
  (free_room ht hc).and (GreenSum.eventual_room (GreenSum.roomCost β) ht hu)

def ColumnTest (X : TangentV) (j : ℕ) (H : ℝ) : Prop :=
  ∀ (hj : j < endIndex),
    let a := d.site (j:=j+1) hj
    let b := d.site (j:=j) hj.le
    ∀ hs : 2*b.S ≤ a.S,
      GreenSum.Limits a b hs (Reading.releasedDifference a b hs) a.field
        (d.current (j:=j) (k:=j+1) hj.le hj X) (d.pointLaw (j+1)) N H

structure KernelArcs (X : TangentV) (j : ℕ) (g H C : ℝ) : Prop where
  free : d.FreeOffsets X j g H C
  drift : d.ColumnTest X j H

variable {d}

theorem ColumnTest.green (u : d.ColumnTest X j H)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β)) (hm : 0 ≤ H)
    (hj : j < endIndex) (x : PT) :
    eLpNorm (d.transferError hj X x) 128 (d.pointLaw (j+1)) ≤ ENNReal.ofReal (reserve N H) := by
  let a := d.site (j:=j+1) hj
  let b := d.site (j:=j) hj.le
  obtain ⟨hl,hu⟩ := d.fit.ratio hj
  have he : 2*b.S ≤ a.S ∧ a.S/b.S ≤ GreenSum.fee N := by
    unfold a b
    rw [d.site_time,d.site_time]
    exact hp.place (d.fit.pos hj.le) hl hu
  have hs : a.S ≤ 1 :=
    under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  exact Reading.drift_bill a b he.1 (d.current (j:=j) (k:=j+1) hj.le hj X)
    hp hm hs he.2 (u hj he.1) x

theorem KernelArcs.point (u : d.KernelArcs X j g H C)
    (hp : KernelAffordable β N θ C) (hg : 0 < g) (hm : 0 ≤ H) : d.PointArcs X j g H :=
  ⟨u.free.free hg hp.1,u.drift.green hp.2 hm⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
