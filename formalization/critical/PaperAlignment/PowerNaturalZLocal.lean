import PaperAlignment.PowerNaturalLogMotion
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
local instance naturalZLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance naturalZLocalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance naturalZLocalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ
open Cubic.Warm
set_option Elab.async false

/-- Before and after offset averaging, one common integer order is used for
the observed input entries and the Hilbert-valued velocity. -/
def NaturalLocal (b : FlatBoard h θ D₀) (i : ℕ) (X : Column) (dP : ℕ) (g H N L : ℝ) : Prop :=
  let v := naturalPowerConstant dP D₀ * (1+Real.log A)^10 * (L/(g*A^θ)) + A^(-N)*H
  ∀ x : UnitTorus, let T := beams ((last)+1) x (b.grid.scale i)
    (∀ t, Even.Bound (ν₀) (FreeSum.NaturalOrder.order dP) (fun z => T (b.turnStep i X t z)) v) ∧
      Even.Bound (ν₀) (FreeSum.NaturalOrder.order dP) (fun z => T (∫ t, b.turnStep i X t z)) v

theorem NaturalLocal_of_size (dP : ℕ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N θ D₀ : ℝ) (ht : 0 < θ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      (b : FlatBoard h θ D₀) {i : ℕ} {X : Column} {g H V L : ℝ},
      i < b.grid.part.count → 0 < g → 1 ≤ g*A → 0 ≤ H →
      b.EarlierSize i X (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) (Shot.factor A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X)
        H (2*historyExponent m+60) →
      (ν₀).real (h.safe (s.grid.firstFace (b.grid.atTime i)))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A) →
      g/4 ≤ |b.spinDen i| → Real.exp (-A) * H ≤ V →
      0 ≤ L → b.NatSignalAt dP i X (s.flat_shot b.grid i) L →
      b.NaturalLocal i X dP g V N L := by
  have hc : 0 < (256*(1+|D₀|)) := by positivity
  filter_upwards [annular_powers ht hc,FreeSum.eventual_clearance ht hc,
    Gauge.account W φ m B, naturalPower_budget dP D₀ N ht, eventually_ge_atTop (64:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))]
    with A ha hclear hacc he hn hr
  intro s w h b i X g H V L hi hg hu hh hs hsafe hd hV hD hsig
  letI := b.turn_pos hi
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  have hl : 1 ≤ Real.log A := by linarith only [ha.1]
  have hH := mul_nonneg (Real.exp_pos (-A)).le hh
  intro x T
  have hp := fun t => (b.naturalPower_step_ball hi hn hD hsig hs hh (hacc s) hr hsafe hl
    (hclear ha.2.2.2.2.1 (b.ready.cells ⟨i,hi⟩)) hg hd t x).mono ((he hg hu hH hD).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV (Real.rpow_nonneg s.pos.le _))))
  exact ⟨hp,projected_average (FreeSum.NaturalOrder.order_ne dP)
    (hp x).pos (b.turnStep i X) T (b.turnStep_strong i X) (b.turnStep_integrable i X) hp⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary


