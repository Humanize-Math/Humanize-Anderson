import Critical.TransitFlatBoard
import Critical.TangentDuoSwitch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTerminalGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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


local notation "last" => s.grid.firstFace (-β*A)

/-- All displacements use the same raw coordinates, including the final shortened cell. -/
def terminalPack (k : ℕ) (Y : Board.Rows Ω A) :
    h.RawMotion (last) UnitTorus (Ix) where
  offset := ⟨volume,⟨by rw [torusVolume4]; norm_num⟩⟩
  pairs := FlatTape.pairSet b.grid b.ready h k
  measures := (FlatTape.sampleRows b.grid Y).readings W (h.channels (last))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_levels : Monotone (level) := by
  intro i j hij
  exact s.grid.first_le ((b.grid.ordered hij).trans (s.flat_shot b.grid j).arc.2)

theorem terminalPack_off {k l : ℕ} (Y : Board.Rows Ω A) (hl : (level) k ≤ l) :
    (b.terminalPack k Y).off (l+1) := by
  intro i hi
  obtain ⟨hi',he⟩ := FlatTape.pair_before b.grid b.ready h k i hi
  exact Nat.lt_succ.mpr (he.le.trans ((b.terminal_levels hi'.le).trans hl))

def terminalValue (k : ℕ) (X : Column) (Y : Board.Rows Ω A) (l : ℕ) (z : ℕ → Ω) :=
  Shot.factor A (r₀) w.2.1.2.1 X •
    (b.terminalPack k Y).response l z

theorem terminalValue_mem (k : ℕ) (X : Column) (Y : Board.Rows Ω A) {l : ℕ} (hl : l ≤ s.grid.k) :
    MemLp (b.terminalValue k X Y l) 128 ((ν₀).restrict (h.safe l)) := by
  have hh := (b.terminalPack k Y).moment (by decide : (128:ℕ) ≠ 0) hl
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hh
  exact hh.const_smul (Shot.factor A (r₀) w.2.1.2.1 X)

def terminalRow (k : ℕ) (X : Column) (Y : Board.Rows Ω A) : Shot.Row Ω A :=
  let p := s.flat_shot b.grid k
  (p.row_for h b.room (b.terminalValue_mem k X Y p.bound) b.measured (b.safe k)
    (r₀) (b.grid.scale k) (D₀*Real.log A) X (Shot.factor A (r₀) w.2.1.2.1 X)).choose

def terminalWalk (X : Column) : ℕ → Board.Rows Ω A
  | 0 => 0
  | k+1 =>
      let Y := terminalWalk X k
      Function.update Y k (b.terminalRow k X Y)

theorem terminal_kept {i k : ℕ} (X : Column) (hi : i < k) :
    b.terminalWalk X k i = b.terminalRow i X (b.terminalWalk X i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [terminalWalk]
    by_cases he : i = k
    · subst k
      exact Function.update_self _ _ _
    rw [Function.update_of_ne he,ih (by omega)]

def terminalReading (i : ℕ) (X : Column) :=
  (s.flat_shot b.grid i).cellReading h (r₀) (b.grid.scale i) (D₀*Real.log A) X
    (b.terminalValue i X (b.terminalWalk X i) ((level) i))

theorem terminal_row_formula {i k : ℕ} (X : Column) (hi : i < k) :
    ∀ᵐ z ∂ν₀, ∀ u, (b.terminalWalk X k i).read u z = b.good.indicator
      (fun t => Shot.trim A (b.terminalReading i X u t / Shot.factor A (r₀) w.2.1.2.1 X)) z := by
  rw [b.terminal_kept X hi]
  let p := s.flat_shot b.grid i
  exact (p.row_for h b.room (b.terminalValue_mem i X (b.terminalWalk X i) p.bound)
    b.measured (b.safe i) (r₀) (b.grid.scale i) (D₀*Real.log A) X (Shot.factor A (r₀) w.2.1.2.1 X)).choose_spec


def terminalMotion (k : ℕ) (X : Column) := b.terminalPack k (b.terminalWalk X k)

theorem terminalMotion_off {k l : ℕ} (X : Column) (hl : (level) k ≤ l) :
    (b.terminalMotion k X).off (l+1) :=
  b.terminalPack_off _ hl

theorem terminalMotion_zero (X : Column) (l : ℕ) : (b.terminalMotion 0 X).response l = 0 := by
  let d := b.terminalMotion 0 X
  have ha (t : UnitTorus) : d.perturb.active t = ∅ := FlatTape.noPairs b.grid b.ready h
  funext z
  change h.jointRate (coord ((last)+1)) l z (d.perturb.average (d.offset : Measure UnitTorus) z) = 0
  simp only [Motion.average,Motion.raw,ha,Finset.sum_empty,integral_zero,map_zero]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
