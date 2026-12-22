import Critical.AnnulusFreeRareRecall
import Critical.AnnulusPointDecompose

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTrialIdleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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


theorem trial_idle {j : ℕ} (hj : j < endIndex)
    (hx : forward (r₀) w.2.1.2.1 X = 0) (u : PT) :
    eLpNorm (d.moved hj X u) 128 (d.pointLaw (j+1)) = 0 ∧
    eLpNorm (d.transferError hj X u) 128 (d.pointLaw (j+1)) = 0 := by
  have he : d.seedEntry hj.le X = 0 := by
    simp only [seedEntry,Shot.expected,Shot.forwardMap,LinearMap.comp_apply,hx,map_zero,
      integral_zero]
  have hpr : Reading.projected (d.seedEntry hj.le X) = 0 := by
    rw [he]
    apply norm_le_zero_iff.mp
    refine Reading.projected_norm 0 le_rfl ?_
    intro k
    exact (Reading.raw_bound (0:Op) k).trans_eq norm_zero
  have hc : d.current hj.le hj X =ᵐ[d.pointLaw (j+1)] 0 :=
    ae_restrict_of_ae (d.prior_idle hj.le hj hx)
  constructor
  · have hm : d.moved hj X u =ᵐ[d.pointLaw (j+1)] 0 := by
      filter_upwards [hc] with z hz
      simp only [moved,hz,hpr,Pi.zero_apply,sub_zero]
      simp [Reading.report,Reading.carry,physicalHeatSmoothedKernel]
    rw [eLpNorm_congr_ae hm, eLpNorm_zero]
  · have ht : d.transferError hj X u =ᵐ[d.pointLaw (j+1)] 0 := by
      filter_upwards [hc] with z hz
      simp [transferError,hz,Reading.drift]
    rw [eLpNorm_congr_ae ht, eLpNorm_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
