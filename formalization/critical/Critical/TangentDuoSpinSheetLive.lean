import Critical.TangentDuoSpinSheetFrame
import Critical.AnnulusFreeTerminalRemote
import Critical.TangentDuoSpinTrack

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spinSheetLiveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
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
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Shot.Thermal Room Even Board FreeSum
local notation "c₁" => 256*(1+|D₀|)
local notation "load₀" => b.terminalRows

structure SheetTests (hi : i < endIndex) (X : Column) (H : ℝ) : Prop where
  near : b.SpinNear hi X H
  precise : b.SpinPrecise hi X H
  gap : ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    ∀ᵐ t ∂(volume : Measure UnitTorus), b.SpinGapTest hi X (b.turnView hi hl hu) t H
  root : b.SpinRemoteRoot hi X H
  step : b.SpinRemoteStep hi X H

variable {b}

theorem SheetFrame.realize {hi : i < endIndex}
    (f : b.SheetFrame hi X g H) (hv : RareVolume A) (hg : 1 ≤ g*(2*A))
    (p : b.SheetTests hi X H) :
    b.SpinSheet hi X g H ∧ b.SpinNear hi X H := by
  have hn : 64 ≤ A := by linarith only [f.large]
  have hw := spin_small_cell f.shortage f.tiny
  have ho : ((b.grid.cells ⟨i,hi⟩):ℝ) ≤ Real.exp (2*A) :=
    (b.spin_order_high hi f.log).trans (Real.exp_le_exp.mpr (by linarith only [s.pos]))
  exact ⟨b.spin_sheet hi f.budget f.shortage f.tiny f.large f.nonneg f.reading f.sharp f.excluded
    (spin_sheet_cost hn f.growth hw f.nonneg f.report (historyExponent m)) f.cutoff hg hv ho
    f.growth p.precise f.depth f.clipped p.gap f.price f.supply f.buffer p.root p.step,p.near⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
