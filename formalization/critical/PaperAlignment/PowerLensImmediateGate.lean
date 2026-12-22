import PaperAlignment.PowerLensImmediateLarge
import PaperAlignment.PowerLensContactGate
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensImmediateGate : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Alarm.OffBall Alarm.OffBall.Source Room
variable [HeatRatio]
variable {D γ : ℝ} {a v o : ℕ}

def LensMovingRates (d : Board s w N θ M) (r Q : ℝ) :=
  ∀ y : ℝ, y ≤ -β*A → A^28*s.startTime ≤ Real.exp y^2 → ∀ {S}, d.ScaleGate y S →
  MeasurableSet S ∧ ∀ (x : UnitTorus) (R : ℝ), R ≤ Real.exp y/A^19 →
    Cloud.SmallConclusion ν₀ (rawInfo W (Metric.closedBall x R)).space S A r Q

theorem moving_gate_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q:ℝ) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), Family m → 103 < m.H → q.δ ≤ β →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ r : ℝ, ∀ᶠ A in atTop,
      ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {x₀ : State} (d : Board s (-A,x₀,0) N θ M),
        Trajectory.Body.Safe β J A x₀ → Through (s.sample x₀) P (-β*A) R → d.LensMovingRates r Q := by
  filter_upwards [Room.calibrated_small_moving W φ β hβ hu Q] with B he
  intro q m hf hh hδ
  filter_upwards [he m hf hh hδ] with R he
  filter_upwards [he] with J he
  intro r
  filter_upwards [he r] with A he
  intro N θ M s x₀ d hx hrun y hy ht₀ S hS
  obtain ⟨h,ha,hk⟩ := he s x₀ hx hrun
  rcases hS with ⟨j,hj,ht,p,rfl⟩ | ⟨j,hj,hj',i,rfl⟩
  · exact ⟨measurableSet_lt measurable_const (entry_measRatio _ _ _),fun x r hr =>
      hk hj ht hy ht₀ p x _ (Metric.closedBall_subset_closedBall hr)⟩
  · refine ⟨m.readMask_meas W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 j i,?_⟩
    intro x r hr
    exact ha j hj i x _ (Metric.closedBall_subset_closedBall
      (hr.trans (div_le_div_of_nonneg_right hj' (pow_nonneg s.pos.le _))))

end Board
end Gauge
end Critical.Shield.Method.Vary
end

