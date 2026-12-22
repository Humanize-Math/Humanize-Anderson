import PaperAlignment.PowerLogMotion
import PaperAlignment.PowerLogTail
import Critical.TangentDuoSize
import Critical.TangentDuoSpinAccept
import Critical.TangentDuoCalibration
import Critical.SpatialRestartOrbitTerminalCalibration
import Critical.ScoreHeatAligned
import Critical.MeterSensorCandidate
import FixedMass.Talenti

/-! The local Lᵖ conclusion of One Motion on the physical terminal mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance zLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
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

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance zLocalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance zLocalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ
open Cubic.Warm
set_option Elab.async false

/-- The probability-measure Lᵖ estimate for all real orders through 128. -/
def MotionBound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (F : Ω → E) (C : ℝ) : Prop :=
  AEStronglyMeasurable F μ ∧ ∀ p : ℝ≥0∞, p ≤ 128 → eLpNorm F p μ ≤ ENNReal.ofReal C

theorem motion_lift {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → E} {C : ℝ}
    (h : Even.Bound μ 128 F C) : MotionBound μ F C := by
  refine ⟨h.measured,fun p hp => ?_⟩
  have he := h.upper
  simp only [Nat.cast_ofNat] at he
  exact (eLpNorm_le_eLpNorm_of_exponent_le hp h.measured).trans he

def Zlocal (b : FlatBoard h θ D₀) (i : ℕ) (X : Column) (g H N : ℝ) : Prop :=
  let v := motionConstant D₀ * (1+Real.log A)^10 * (b.terminalRows.D i X/(g*A^θ)) + A^(-N)*H
  ∀ x : UnitTorus, let T := beams ((last)+1) x (b.grid.scale i)
    (∀ t, MotionBound (ν₀) (fun z => T (b.turnStep i X t z)) v) ∧
      MotionBound (ν₀) (fun z => T (∫ t, b.turnStep i X t z)) v

theorem Zlocal_of_size (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N θ D₀ : ℝ) (ht : 0 < θ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      (b : FlatBoard h θ D₀) {i : ℕ} {X : Column} {g H : ℝ},
      i < b.grid.part.count → 0 < g → 1 ≤ g*A → 0 ≤ H →
      b.EarlierSize i X (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) (Shot.factor A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X)
        H (2*historyExponent m+60) →
      (ν₀).real (h.safe (s.grid.firstFace (b.grid.atTime i)))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A) →
      g/4 ≤ |b.spinDen i| → b.Zlocal i X g H N := by
  have hc : 0 < (256*(1+|D₀|)) := by positivity
  filter_upwards [annular_powers ht hc,FreeSum.eventual_clearance ht hc,
    Gauge.account W φ m B, motion_budget D₀ N ht, eventually_ge_atTop (64:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))]
    with A ha hclear hacc he hn hr
  intro s w h b i X g H hi hg hu hh hs hsafe hd
  letI := b.turn_pos hi
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  have hl : 1 ≤ Real.log A := by linarith only [ha.1]
  have hD : 0 ≤ b.terminalRows.D i X := ENNReal.toReal_nonneg
  intro x T
  have hp := fun t => (b.log_step_ball hi hn hs hh (hacc s) hr hsafe hl
    (hclear ha.2.2.2.2.1 (b.ready.cells ⟨i,hi⟩)) hg hd t x).mono (he hg hu hh hD)
  exact ⟨fun t => motion_lift (hp t),motion_lift (projected_average (by decide)
    (hp x).pos (b.turnStep i X) T (b.turnStep_strong i X) (b.turnStep_integrable i X) hp)⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
