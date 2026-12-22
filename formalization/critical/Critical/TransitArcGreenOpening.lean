import Critical.AnnulusBallBuffer
import Critical.CollarMargin
import Critical.TransitArcGreenCompact
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenOpeningFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Even.Pieces
variable {n D : ℕ}

open Shot.Backheat Room Alarm.OffBall.Source
local notation "pair" => ((ℕ → Ω) × (ℕ → Ω))
local notation "site₀" => d.site (j:=j)


variable {D₁ : ℝ}
open Critical.Collar.Profile (layouts)



include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem opening_window {o : ℕ} (hj : j < endIndex)
    (hu : (rad (j+1))^2/(rad j)^2 ≤ N^(1/10000:ℝ))
    (hτ : (rad j)^2 ≤ A^o*s.startTime) :
    s.grid.t (ind j+1) ≤ A^(o+2)*s.grid.t 0 ∧ s.grid.t (ind (j+1)+1) ≤ A^(o+2)*s.grid.t 0 := by
  have ha := s.pos
  have ha' : 1 ≤ A := by linarith only [s.large]
  have hp := d.fit.pos hj.le
  have hprod : N^(1/10000:ℝ) ≤ A :=
    (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le (by norm_num : (1:ℝ)/10000 ≤ 1)).trans
      ((Real.rpow_one N).le.trans d.fit.low)
  have h₁ : (rad (j+1))^2 ≤ A*(rad j)^2 :=
    (div_le_iff₀ (by positivity)).mp (hu.trans hprod)
  have he (k : ℕ) (hk : k ≤ endIndex) (hr : (rad k)^2 ≤ A*(rad j)^2) :
      s.grid.t (ind k+1) ≤ A^(o+2)*s.grid.t 0 := by
    have hl := d.restart_level_open hk
    have hx : s.grid.t (ind k) ≤ (rad k)^2 :=
      ((d.room.self_of_nhds).shot_before hl (s.scheduled d.fit d.small hk).arc).trans_eq (d.site_time hk)
    have ht := hx.trans (hr.trans (mul_le_mul_of_nonneg_left hτ ha.le))
    rw [s.grid.start]
    refine (s.grid.step _ hl).2.trans ((mul_le_mul ?_ ht (s.grid.pos _).le ha.le).trans_eq ?_)
    · linarith only [s.large,q.setup.step,q.setup.small]
    rw [pow_add]
    ring
  exact ⟨he j hj.le (le_mul_of_one_le_left (sq_nonneg _) ha'),he _ hj h₁⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
