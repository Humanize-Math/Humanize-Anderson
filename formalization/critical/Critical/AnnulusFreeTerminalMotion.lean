import Critical.AnnulusFreeTerminalRemote
import Critical.TangentDuoSpinCeiling
import Critical.TangentDuoSpinCosts


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeTerminalMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
local instance freeTerminalMotionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeTerminalMotionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even

private theorem turnStep_sharp (i : ℕ) (X : Column) (t : UnitTorus) {H : ℝ}
    (ha : annularGain A 128 ≤ Real.exp (13*A))
    (hf : |Shot.factor A (r₀) w.2.1.2.1 X| ≤ H) :
    Bound (ν₀) 256 (fun z => b.turnStep i X t z) (Real.exp (26*A)*H) := by
  let V := b.terminalMotion (i+1) X
  let Y := FlatTape.sampleRows b.grid (b.terminalWalk X (i+1))
  have hb := Y.at_offset W (h.channels (last))
      (V.pairs.stencil (last)) (by decide:(128:ℕ)≠0) (Real.exp_pos _).le (by
        intro i t
        have hY : Measurable (Y.G i t) := (Y.measured i).comp
          (measurable_const.prodMk measurable_id)
        refine (Bound.constant (x:=Real.exp (10*A)) (Real.norm_of_nonneg
          (Real.exp_pos _).le).le).major hY.aestronglyMeasurable ?_
        exact .of_forall fun z => by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Y.bound i t z)
      (b.batch (i+1) i) (Finset.filter_subset _ _) t
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  refine (hb.scale c).mono ?_
  rw [Real.norm_eq_abs,mul_comm]
  have hw : annularGain A 128 * Real.exp (10*A) ≤ Real.exp (26*A) := by
    refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [s.pos])
  exact mul_le_mul hw hf (abs_nonneg _) (Real.exp_pos _).le

theorem spin_total_remote (hi : i < endIndex) [NeZero (b.grid.cells ⟨i,hi⟩)]
    (t : UnitTorus) (hn : 64 ≤ A) (hl : 400 ≤ Real.log A)
    (hh : 0 ≤ H) (ha : annularGain A 128 ≤ Real.exp (13*A))
    (hf : forward (r₀) w.2.1.2.1 X ≠ 0 → Shot.factor A (r₀) w.2.1.2.1 X ≤ H)
    (hg : 0 < g) (hx : 1 ≤ g*A) (hd : g/4 ≤ |b.spinDen i|)
    (h₁ : normal256 ≤ A) (h₂ : Turn.stop ≤ A) :
    Even.Bound (ν₀) 256 (b.spinTotal hi X t) (Real.exp (26*A)*H) := by
  by_cases hz : forward (r₀) w.2.1.2.1 X = 0
  · have hb := b.spin_total_256 (X:=X) hi t hn hl (le_rfl : (0:ℝ) ≤ 0)
      (by rw [hz,norm_zero,mul_zero]) hg hx hd h₁ h₂
    exact hb.mono (by rw [mul_zero]; positivity)
  have he := b.spinTotal_step hi X t
  have hb := b.turnStep_sharp (H:=H) i X t ha (by rw [abs_of_pos (Shot.factor_pos _ _ _ _)];exact hf hz)
  exact ⟨hb.pos,hb.measured.congr he, (eLpNorm_congr_ae he.symm).le.trans hb.upper⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
