import Critical.AnnulusFreeCollect
import Critical.AnnulusFreeReceipt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointClippedCubeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusFreePointClippedCubeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointClippedCubeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




theorem live_uncut (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hm : d.Retention) (hs : d.SafeCost)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hh : 0 ≤ H) :
    Bound (d.pointLaw j) 128 (d.fullRead hj X t i)
      (2*cellPrice N M*((load₀).D j X + reserve N H/2)) := by
  let c := historyExponent m+52
  let Y := Real.exp (c*A)*H
  let a := d.site hj.le
  let D := 4/β^2 / a.S
  let p := s.scheduled d.fit d.small hj.le
  have hp := s.pos
  have hc : kineticCost s ≤ Real.exp ((historyExponent m + 11)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans hm.first
  have hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Y := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    unfold Y c
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hh
  have ha := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hF : Capped ν₀ 256 (d.current hj.le hj.le X) (D*(3*Y)) :=
    (d.current_256 hj.le hj.le X (hhi.2.1 _ p.bound) (hhi.2.2 hj.le _ p.bound)).mono
      (mul_le_mul_of_nonneg_left (by change _ + (Y+Y) ≤ _; linarith only [hz]) hd)
  obtain ⟨U,hU,hU'⟩ := hF
  have hx := d.cube_average hj.le X ⟨U,hU.limit (by decide : 128 ≤ 256),hU'⟩ (tile t i)
  have he : d.penalty j * (3*Y) ≤ reserve N H := by
    refine le_trans ?_ (live_reserve_tail hn d.fit.low hh)
    have h₁ : 3 ≤ Real.exp A := by linarith only [d.fit.low,hn,Real.add_one_le_exp A]
    have h₂ : 0 ≤ Y := mul_nonneg (Real.exp_pos _).le hh
    refine (mul_le_mul (d.penalty_bound _ hm.report (hs _ hj.le))
      (mul_le_mul_of_nonneg_right h₁ h₂) (by positivity) (Real.exp_pos _).le).trans_eq ?_
    unfold Y c
    rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
    ring_nf
  have he' : Real.sqrt ((ν₀).real ((h₀).safe (level s N θ j))ᶜ) *
      (Reading.report_bound.choose * a.S * (D*(3*Y))) ≤ reserve N H := by
    refine le_trans (le_of_eq ?_) he
    have hD : a.S * D = 4/β^2 := mul_div_cancel₀ _ ha.ne'
    unfold penalty
    rw [← hD]
    ring
  have hx' : Bound (d.pointLaw j) 128 (d.reading hj X (tile t i))
      (2*cellPrice N M*((load₀).D j X + reserve N H/2)) := by
    refine hx.mono ?_
    change cellPrice N M * _ ≤ _
    rw [show 2*cellPrice N M*((load₀).D j X + reserve N H/2) =
      cellPrice N M * (2*(load₀).D j X + reserve N H) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he') (by unfold cellPrice; positivity)
  have had : d.reading hj X (tile t i) =ᵐ[d.pointLaw j] d.fullRead hj X t i := by
    filter_upwards [ae_restrict_mem ((h₀).safe_meas p.bound)] with z hz'
    change d.cellProbe hj t i (d.current hj.le hj.le X z - ∫ b, d.current hj.le hj.le X b ∂ν₀) =
      d.cellProbe hj t i (d.rowDirection hj.le X z) -
        d.cellProbe hj t i (d.centeringShift hj X)
    rw [d.row_direction_at hj.le X z hz',centeringShift,map_sub,map_sub,map_sub]
    abel
  exact ⟨hx'.pos,hx'.measured.congr had,(eLpNorm_congr_ae had).symm.le.trans hx'.upper⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
