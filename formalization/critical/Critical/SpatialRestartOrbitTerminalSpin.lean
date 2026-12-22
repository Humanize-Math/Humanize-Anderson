import Critical.SpatialRestartOrbitTerminalTwist
import Critical.SpatialRestartOrbitTerminalSamples
import Critical.TangentDuoPast











noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalSpinInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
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
local instance orbitTerminalSpinSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitTerminalSpinBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


def spinRoot (i : ℕ) (X : Column) (z : ℕ → Ω) :=
  b.earlierMark i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X)
    (s.flat_shot b.grid i) z - Reading.projected ((s.flat_shot b.grid i).expected h (r₀) X)

theorem spinRoot_meas (i : ℕ) (X : Column) :
    AEStronglyMeasurable (b.spinRoot i X) ((ν₀).restrict (h.safe ((level) (i+1)))) := by
  refine AEStronglyMeasurable.sub ?_ aestronglyMeasurable_const
  exact (b.earlier_measured i X (forward (r₀) w.2.1.2.1 X)
    (Shot.factor A (r₀) w.2.1.2.1 X) (s.flat_shot b.grid i)).mono_measure
      (Measure.restrict_mono (h.heat_safe (b.terminal_levels (Nat.le_succ i))) le_rfl)

theorem turnStep_integrable (i : ℕ) (X : Column) :
    ∀ᵐ z ∂ν₀, Integrable (fun t => b.turnStep i X t z) (volume : Measure UnitTorus) := by
  filter_upwards [b.term_integrable (i+1) X] with z hf
  unfold turnStep
  exact (integrable_finset_sum _ (fun e h => hf e (Finset.mem_filter.mp h).1)).smul (Shot.factor A (r₀) w.2.1.2.1 X)

theorem turnStep_delta (i : ℕ) (X : Column) :
    ∀ᵐ z ∂ν₀, b.terminalDelta i (i+1) X ((level) i) z =
      -(h.jointRate (π₁) ((level) i) z (∫ t, b.turnStep i X t z)) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  filter_upwards [b.prefix_average (Nat.le_succ i) X] with z he
  let F := (b.terminalMotion (i+1) X).perturb
  let G := (b.terminalMotion i X).perturb
  let U := h.jointRate (π₁) ((level) i) z
  unfold turnStep
  rw [integral_smul,← he]
  change (c:ℂ) • (U (G.average volume z) - U (F.average volume z)) =
    -(U (c • (F.average volume z - G.average volume z)))
  rw [map_smul,map_sub,←smul_neg,neg_sub]
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]

theorem spin_difference (i : ℕ) (X : Column) (z : ℕ → Ω) :
    b.turnCentered i X z - b.spinRoot i X z =
      turnArm (b.front i) z (- b.terminalDelta i (i+1) X ((level) i) z) := by
  let a := b.front i
  let v := forward (r₀) w.2.1.2.1 X
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let U := b.earlierJet (i+1) X v c ((level) i) z
  let T := b.earlierJet i X v c ((level) i) z
  rw [turnCentered,spinRoot,sub_sub_sub_cancel_right,← b.earlier_delta i (i+1) X v]
  change Shot.sandwich a z v.2.1 U - Shot.sandwich a z v.2.1 T =
    (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * ((-(U-T))*a.G z))
  rw [Shot.sandwich,Shot.sandwich,← smul_sub,← mul_sub,add_sub_add_left_eq_sub,
    ← sub_mul,Complex.ofReal_neg,neg_smul,← smul_neg,← mul_neg,← neg_mul]

theorem spin_formula (i : ℕ) (X : Column) :
    ∀ᵐ z ∂ν₀, b.turnCentered i X z =
      b.spinRoot i X z + ∫ t, b.turnTest i z (b.turnStep i X t z) := by
  filter_upwards [b.turnStep_integrable i X,b.turnStep_delta i X] with z hz hδ
  rw [(b.turnTest i z).integral_comp_comm hz,add_comm,← sub_eq_iff_eq_add,
    b.spin_difference,hδ,neg_neg]
  rfl

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
