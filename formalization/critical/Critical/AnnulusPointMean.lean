import Critical.TangentThermalSymbol
import Critical.AnnulusPointObserved
import Critical.TangentThirdMeanStep
import Critical.AnnulusConstantUse


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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


include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem radius_time (hj : j ≤ endIndex) :
    let p := s.scheduled d.fit d.small hj
    ((h₀).contact p.bound p.arc).S = rad j ^ 2 := by
  change Real.exp (-(-Real.log (rad j))) ^ 2 = _
  rw [neg_neg,Real.exp_log (d.fit.pos hj)]

theorem valid_mean (X : TangentV) (j : ℕ) (hj : j ≤ endIndex) :
    d.validMean X j := by
  let p := s.scheduled d.fit d.small hj
  have ht := sq_pos_of_pos (d.fit.pos hj)
  have hu : ((h₀).contact p.bound p.arc).S ≤ 1 :=
    under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  unfold validMean
  rw [d.reading_fourth,Fourth.Thermal.limit,mul_div_cancel₀ _ ht.ne']
  simp only [meanField,min_eq_left hj]
  exact (Fourth.Thermal.Estimate.heat (p.paired_estimate (h₀) d.room (r₀) X hu)
    (Fourth.Thermal.cut_bounds j ht.le).1).sharp

def diagonal (hj : j ≤ endIndex) (X : TangentV) :=
  (s.scheduled d.fit d.small hj).centerValue (h₀) (r₀) X

theorem diagonal_price (hj : j ≤ endIndex) (X : TangentV) (x : UnitTorus × UnitTorus) :
    ‖d.diagonal hj X x‖ ≤ Reading.charge * d.meanBill X j := by
  let p := s.scheduled d.fit d.small hj
  have hu : ((h₀).contact p.bound p.arc).S ≤ 1 :=
    under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have ht := d.radius_time hj
  have hb := Fourth.Thermal.cut_bounds j (sq_nonneg (rad j))
  have he := Reading.projected_thermal (h₀).cube (show 0 < ((h₀).contact p.bound p.arc).S from
      ((h₀).contact p.bound p.arc).positive) hu hb.1 (hb.2.trans ht.ge)
    (p.paired_released (h₀) d.room (r₀) X) x
  rw [meanBill,d.reading_mass _ hj,d.reading_matrix _ hj,d.reading_fourth]
  simp only [meanField,min_eq_left hj]
  unfold diagonal Shot.centerValue
  simpa only [ht,p] using he

end Board
end Gauge
end Critical.Shield.Method.Vary


