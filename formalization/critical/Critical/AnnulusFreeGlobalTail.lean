import Critical.AnnulusFreeHigher
import Critical.AnnulusFreeRowPayment

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreeTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusFreeTailSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreeTailBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




/-- The unclipped scalar readout, extended by the differentiated physical
noise response outside the varying safe set. Its offset is deterministic. -/
def fullRead (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (z : ℕ → Ω) : ℝ :=
  d.centeredMeasurement hj X t i z - d.cellProbe hj t i (d.centeringShift hj X)

theorem fullRead_good (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {z : ℕ → Ω} (hz : z ∈ d.good) :
    d.fullRead hj X t i z = d.reading hj X (tile t i) z := by
  rw [fullRead,←d.centered_on_good hj X t i z hz,sub_sub_cancel]

theorem fullRead_bound (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hb : d.RowBudget) {c : ℝ} (hh : d.Higher X 256 H c)
    (hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (c*A)*H) :
    Bound ν₀ 256 (d.fullRead hj X t i)
      (9*(Shot.readingCost (ℓ₀)*(4/β^2))*(Real.exp (c*A)*H)) := by
  let Y := Real.exp (c*A)*H
  let a := d.site hj.le
  let D := 4/β^2 / a.S
  let p := s.scheduled d.fit d.small hj.le
  let Z := fun z => p.forwardMap (h₀) (r₀) z X
  let F := d.current hj.le hj.le X
  let G := (h₀).safe (level s N θ j)
  have hy : 0 ≤ Y := (norm_nonneg _).trans hh.1
  have ha := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hw := hh.2.1 _ p.bound
  have hF : Capped ν₀ 256 F (D*(3*Y)) :=
    (d.current_256 hj.le hj.le X hw (hh.2.2 hj.le _ p.bound)).mono
      (mul_le_mul_of_nonneg_left (by change _ + (Y+Y) ≤ _; unfold Y; linarith only [hz]) hd)
  have hZ : Capped ν₀ 256 (Gᶜ.indicator Z) (D*(3*Y)) := by
    refine ((d.forward_256 hj.le X hw).mono (mul_le_mul_of_nonneg_left ?_ hd)).major ?_
    · change _ + Y ≤ _
      unfold Y at hy ⊢
      linarith only [hy,hz]
    refine .of_forall fun z => ?_
    change ‖Gᶜ.indicator Z z‖ ≤ ‖Z z‖
    by_cases hz' : z ∈ Gᶜ
    · rw [Set.indicator_of_mem hz']
    rw [Set.indicator_of_not_mem hz',norm_zero]
    exact norm_nonneg _
  have hX := ((hF.center (by decide)).sub hZ (by decide))
  have hr := Shot.readingCost_pos (ℓ₀)
  have hu := under ((d.radius_upper hj.le).trans (by linarith only [s.pos]))
  have hme : AEStronglyMeasurable (d.fullRead hj X t i) (ν₀) :=
    (d.row_direction_zero hj.le X hb (d.cellProbe hj t i)).1.1.sub aestronglyMeasurable_const
  refine ((hX.weighted (mul_nonneg hr ha.le) ?_).bound hme).mono ?_
  · refine .of_forall fun z => ?_
    have he : d.rowDirection hj.le X z - d.centeringShift hj X =
        (F z - ∫ b, F b ∂ν₀) - Gᶜ.indicator Z z := by
      let U := rowArm a z (d.U hj.le X (level s N θ j) z)
      have hf : F z = Z z + U := rfl
      rw [hf]
      change (G.indicator Z z - d.seedEntry hj.le X + U) -
        ((∫ b, F b ∂ν₀) - d.seedEntry hj.le X) = _
      by_cases hg : z ∈ G
      · rw [Set.indicator_of_mem hg,Set.indicator_of_not_mem (show z ∉ Gᶜ from fun h => h hg)]
        abel
      rw [Set.indicator_of_not_mem hg,Set.indicator_of_mem (show z ∈ Gᶜ from hg)]
      abel
    rw [fullRead,centeredMeasurement,←map_sub,he]
    exact Shot.cube_cost p (h₀) hu (d.fit.pos hj.le) (ℓ₀) _ _
  have he : a.S * D = 4/β^2 := mul_div_cancel₀ _ ha.ne'
  refine le_of_eq (Eq.trans ?_ (show 9*(Shot.readingCost (ℓ₀)*(a.S*D))*Y = _ from by
    rw [he]))
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
