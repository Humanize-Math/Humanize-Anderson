import Critical.AnnulusFreeGradientPanel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientMatchedViewFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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

local instance annularGradientMatchedViewSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientMatchedViewBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum

def PointPatterns (hj : j < endIndex) (g : ℝ) : Prop :=
  ∃ v : FreeSum.View (ord) N θ, v.old = (d.site hj.le).S ∧
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∃ κ Y, d.Patterns hj v t g κ Y

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_view (hj : j < endIndex) (hN : 4 ≤ N^θ) :
    ∃ v : FreeSum.View (ord) N θ, v.old = (d.site hj.le).S := by
  have hr := d.fit.pos hj.le
  have hl := (d.fit.ratio hj).1
  have hd : N^θ/2 ≤ (Tangent.Radii.order N A θ j:ℝ)*rad (j+1) := by
    rw [mul_comm,← div_inv_eq_mul,inv_order hj]
    exact hl
  have ho : (0:ℝ) < Tangent.Radii.order N A θ j := by
    have hu : 0 < (ord) :=
      (Nat.mul_pos (by decide : (0:ℕ)<4) (d.grids (k:=j+1) hj).annulus).trans_le
        ((d.grids (k:=j+1) hj).cells ⟨j,Nat.lt_succ_self j⟩)
    exact_mod_cast hu
  have hx : 1/(Tangent.Radii.order N A θ j:ℝ) ≤ rad (j+1) := by
    rw [div_le_iff₀ ho,mul_comm]
    linarith only [hd,hN]
  refine ⟨⟨(d.site (j:=j+1) hj).a,rad (j+1),(d.site hj.le).S,d.fit.pos hj,
    (d.site hj.le).positive,?_,?_,hx,hd⟩,rfl⟩
  · rw [d.site_time]
    have hb : 2*rad j ≤ rad (j+1) := (le_div_iff₀ hr).mp (by linarith only [hl,hN])
    nlinarith only [pow_le_pow_left₀ (by positivity) hb 2,sq_nonneg (rad j)]
  · rw [← d.site_time (j:=j+1) hj]
    exact under ((d.radius_upper hj).trans (by linarith only [s.pos]))

end Board
end Gauge
end Critical.Shield.Method.Vary
