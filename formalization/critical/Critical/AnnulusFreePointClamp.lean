import Critical.AnnulusFreePointPaired
import Critical.AnnulusFreePointInside
import Critical.AnnulusFreePointExtent
import Critical.AnnulusEvenField

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointClampFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusFreePointClampSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointClampBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




open scoped ProbabilityTheory

theorem point_clamp (hj : j < endIndex) (t : UnitTorus) (i : C₁) (p : PT)
    (L : Op →L[ℝ] ℝ)
    (hL : ∀ T, ‖L T‖ ≤ cellPrice N M * ‖Reading.report (d.site hj.le).positive T p‖)
    (hL' : ∀ T, ‖L T‖ ≤ Shot.readingCost (ℓ₀)*(d.site hj.le).S*‖T‖)
    (ht : θ ≤ 1/100000000) (hq : Shortage N θ M) (hh : 0 ≤ H)
    (hr : d.NearReports hj X H)
    (h₁ : dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j))
    (h₂ : dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j))
    (hb : d.RowBudget) (hm : d.Retention)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N)
    (hp : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A))) :
    let F := fun z => L (d.rowDirection hj.le X z)
    let G := (ν₀)[F | d.localRead hj t i]
    Bound ν₀ 128 G (2*(cellPrice N M * (load₀).D j X + N^(-1/7:ℝ)*H)) ∧
      Bound ν₀ 128 (fun z => F z - G z) (3*(N^(-1/7:ℝ)*H)) := by
  intro F G
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have hw : cellPrice N M ≤ N := by
    refine le_trans (b:=allowance N θ) (by linarith only [hq.cash,hc]) ?_
    unfold allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [ht] : θ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  let S := (h₀).safe (level s N θ j)
  have hz : MeasurableSet S := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (d.safe j hj))).trans hp
  obtain ⟨D,hY,hD⟩ := d.point_price hj L hL' hb hm hhi hf hn hw
  have hD' := hD.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hq.large (by norm_num : (-1/6:ℝ) ≤ -1/7)) hh)
  have hi := d.row_direction_zero hj.le X hb L
  refine Twin.conditional_row (d.localRead_le hj t i) hi.1 hi.2 hY hz hw' hD' ?_
    (d.ordinary_near hj t i p L hL ht hq hh hr h₁ h₂)
  refine (d.entry_128 hj.le X p).capped.weighted hc ?_
  filter_upwards [ae_restrict_mem hz] with z h
  unfold F
  rw [d.row_direction_at hj.le X z h,map_sub,sub_add_cancel]
  exact hL _

end Board
end Gauge
end Critical.Shield.Method.Vary
