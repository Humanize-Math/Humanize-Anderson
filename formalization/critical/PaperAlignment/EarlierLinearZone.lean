import PaperAlignment.CrudeReach

/-! Physical support of a motion prefix at a threshold linear in the logarithmic scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierLinearZoneFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "rad" => Tangent.Radii.radius N A θ
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_zone_linear (h : Regime C N θ) {F : ℝ} (hf : 0 ≤ F) (ha : N ≤ A)
    (hu : 3*F*A ≤ R) :
    Cubic.Warm.zone N F θ ((Real.sqrt N*Real.exp t)^2) ≤ R*Real.exp t := by
  have hn := h.ready.large
  have hN := zero_lt_one.trans_le hn
  have hs := Real.sqrt_pos.mpr hN
  have ht : N^(θ/2) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [h.short])
  have hl : Real.log N ≤ 2*Real.sqrt N := by
    have hh := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt hN.le] at hh
    linarith only [hh]
  rw [Cubic.Warm.zone,Real.sqrt_sq (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show N^(θ/2)+Real.log N ≤ 3*Real.sqrt N by linarith only [ht,hl]) hf)
      (by positivity : 0 ≤ Real.sqrt N*Real.exp t)).trans ?_
  rw [show F*(3*Real.sqrt N)*(Real.sqrt N*Real.exp t) =
       (3*F*(Real.sqrt N)^2)*Real.exp t by ring,Real.sq_sqrt hN.le]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3*F)).trans hu) (Real.exp_pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary