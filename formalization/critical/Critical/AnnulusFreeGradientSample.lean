import Critical.AnnulusFreeGradientDegree
import Critical.AnnulusFreeGradientColumnStep
import Critical.AnnulusFreeGradientRadii
import Critical.AnnulusConstantUse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientSampleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable [StandardBorelSpace Ω]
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

local instance annularGradientSampleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientSampleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum

open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

local notation "π₀" => coord (endLevel+1)
local notation "t₀" => 1/(ord:ℝ)
local notation "i₀" => level s N θ j

variable {κ Y : ℝ}

open Room (HeatedColumn column)

local notation "D₂" => Real.exp (-256*((historyExponent m+63)*A))

local notation "ε₀" => 1/N^12

open Room (ScaledEighth)

omit [StandardBorelSpace Ω] in
include d in
private theorem exposure_level {j : ℕ} (hj : j ≤ endIndex) :
    level s N θ j < endLevel+1 := by
  apply Nat.lt_succ_of_le
  exact s.grid.first_le ((d.radius_upper hj).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact (s.endShot d.fit d.small).arc.2))

omit [StandardBorelSpace Ω] in
theorem exposure_radius (hw : w ∈ Plate β J A) (hj : j ≤ endIndex)
    (hn : 100 ≤ N) (hφ : 2*φ.radius ≤ Real.exp (Real.log N / 100)) :
    (rad j) ≤ 1/2 ∧ Real.sqrt (s.grid.t (i₀)) ≤ (rad j) ∧
      (h₀).data.i.ε * φ.radius ≤ (rad j) ∧ (i₀) < endLevel+1 := by
  have ha := hn.trans d.fit.low
  have h₂ : (2:ℝ) ≤ Real.exp (A/100) := by
    linarith only [ha,Real.add_one_le_exp (A/100)]
  have he := (Real.log_le_iff_le_exp (d.fit.pos hj)).mp (d.radius_upper hj)
  rw [neg_div,Real.exp_neg,← one_div] at he
  refine ⟨he.trans (one_div_le_one_div_of_le (by norm_num) h₂),?_⟩
  have hu := (s.scheduled d.fit d.small hj).arc.1
  have hl := (s.scheduled d.fit d.small hj).bound
  rw [Mesh.logPoint,min_eq_left hl] at hu
  have ht := (Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _)) (d.fit.pos hj)).mp hu
  refine ⟨ht,?_,d.exposure_level hj⟩
  have hphase : -A + Real.log N/100 ≤ Tangent.Radii.phase N A θ j := by
    rw [←d.fit.time_zero]
    unfold Tangent.Radii.phase
    rw [Nat.cast_zero,sub_zero]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (sub_le_self _ (Nat.cast_nonneg _)) d.fit.width.le) _
  rw [show (h₀).data.i.ε = Real.exp (-(-w.1)) from record_scale (h₀).pos w.2.1]
  refine le_trans ?_ (d.fit.brackets hj).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_assoc,mul_comm φ.radius]
  refine (mul_le_mul_of_nonneg_left hφ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hw.1,hphase]


def SensorMoments (hj : j ≤ endIndex) (n : ℕ) (κ : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ D₂ ∧
    ∀ᵐ z ∂ν₀, z ∉ E → z ∈ (h₀).safe (i₀) →
      (h₀).FullMoments (i₀) z κ (Room.probeMoment N θ n) ∧
      ∀ x, Room.ScaledEighth (Room.column (d.site hj) z
        (show 0 < (d.site hj).S/16 by linarith only [(d.site hj).positive]) x)
        x (4*κ) (rad j) (gradientSize N θ)

end Board
end Gauge
end Critical.Shield.Method.Vary
