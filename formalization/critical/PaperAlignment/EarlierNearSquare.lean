import PaperAlignment.EarlierNearResidual

/-! Moment estimates for extending the two separate error budgets to the exceptional set. -/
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

variable {K₀ : ℝ}


open scoped ENNReal
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {E : Set α} {D : ℝ}

theorem earlier_moment_square (Z : α → ℝ) (hz : Bound μ 256 Z D) :
    Bound μ 128 (fun z => ‖Z z‖^2) (D^2) := by
  have he (z) : ‖‖Z z‖^2‖^128 = ‖Z z‖^256 := by
    rw [Real.norm_of_nonneg (sq_nonneg _),←pow_mul]
  refine Bound.of_moment (by decide) (sq_nonneg _) (hz.measured.norm.pow 2) ?_ ?_
  · simpa only [he] using hz.mem.integrable_norm_pow (by decide)
  · simp only [he,←pow_mul]
    exact hz.moment (by decide)

theorem earlier_moment_indicator [IsFiniteMeasure μ] (hA : 1 ≤ A)
    (hE : MeasurableSet E)
    (hp : μ.real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A)))) :
    Bound μ 128 (E.indicator (fun _ => (1:ℝ))) (Real.exp ((2-4*frozenExponent q m.H K)*A)) := by
  let r := Real.exp ((2-4*frozenExponent q m.H K)*A)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have he : μ.real E ≤ r^128 := by
    refine hp.trans ((mul_le_mul_of_nonneg_right
      (show 2 ≤ Real.exp (256*A) by linarith only [hA,Real.add_one_le_exp (256*A)])
      (Real.exp_pos _).le).trans_eq ?_)
    unfold r
    rw [←Real.exp_add,←Real.exp_nat_mul]
    ring_nf
  refine ⟨hr,aestronglyMeasurable_const.indicator hE,?_⟩
  rw [eLpNorm_indicator_const hE (by positivity) (by simp),enorm_one,one_mul,
    ENNReal.toReal_natCast,one_div]
  have h : μ E ≤ (ENNReal.ofReal r)^(128:ℕ) := by
    rw [← ENNReal.ofReal_pow hr]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ E) (pow_nonneg hr _)).mpr he
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,mul_inv_cancel₀ (by positivity),ENNReal.rpow_one]

end Board
end Gauge
end Critical.Shield.Method.Vary