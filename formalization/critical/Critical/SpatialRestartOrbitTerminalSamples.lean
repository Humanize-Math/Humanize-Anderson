import Critical.SpatialRestartOrbitTerminalView
import Critical.AnnulusFreeSamples
import Critical.AnnulusFreeRaw
import Critical.AnnulusFreeIdentity
import Critical.AnnulusFreeWindow


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalSamplesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "load₀" => b.terminalRows

def turnCentered (i : ℕ) (X : Column) (z : ℕ → Ω) :=
  b.afterTurn i X z - Reading.projected ((s.flat_shot b.grid i).expected h (r₀) X)

theorem turn_pair (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (X : Column) (p : Atom) :
    b.returnedRow i X p = (b.turnView hi hl hu).paired p (b.turnCentered i X) := by
  let v := b.turnView hi hl hu
  let a := b.front (i+1)
  have he : a.S = v.w^2 := h.true_arc_time (s.flat_shot b.grid (i+1)).bound
    (s.flat_shot b.grid (i+1)).arc
  funext z
  change Reading.report a.positive (Reading.carry a (b.front i) (b.turnCentered i X z)) p = _
  rw [Reading.carry_test a (b.front i) v.spans v.small he rfl v.positive,he]
  rfl

/-- The measured rows on the actual conditional noise cells.
The replacement term accounts for the displaced noise samples. -/
def TurnSamples (i : ℕ) (X : Column) (g H C : ℝ) : Prop :=
  ∀ (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    ∀ p : Atom, Nonempty (FreeSum.Samples (OffBall.regions W) C ((load₀).D i X)
      g ((load₀).b i X) (Board.reserve A H) (b.ready.cells ⟨i,hi⟩)
      (b.turnView hi hl hu) p (b.turnCentered i X) (h.safe ((level) (i+1))))

variable {b}

theorem terminal_samples (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (ht : 0 < θ) (hu : θ ≤ 1/50000) (hc : 0 < C) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ} {X : Column} {g H : ℝ},
      i < b.grid.part.count → 0 < g → 0 ≤ H → 0 ≤ b.terminalRows.D i X →
      b.TurnSamples i X g H C → ∀ p : Atom, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) 128
        (b.returnedRow i X p) (flatPropagation A θ g (b.terminalRows.D i X)
          (b.terminalRows.b i X)+Board.reserve A H) := by
  filter_upwards [annular_powers ht hc, FreeSum.displaces ht hc.le,
    FreeSum.eventual_clearance ht hc,FreeSum.price ht hc.le] with A hh hd hq hp
  intro s w h D₀ b i X g H hi hg hH hD hs p
  letI := b.turn_pos hi
  obtain ⟨r⟩ := hs hi hh.2.1 hu p
  have ha := s.pos
  refine Bound.capped ⟨by unfold flatPropagation Board.reserve; positivity,
    b.turn_return_meas i X p, ?_⟩
  rw [b.turn_pair hi hh.2.1 hu X p]
  exact r.estimate hp hh.2.2.2.2.2 hd (hq hh.2.2.2.2.1 (b.ready.cells ⟨i,hi⟩)) hg
    (fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (b.ready.cells ⟨i,hi⟩) k y)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
