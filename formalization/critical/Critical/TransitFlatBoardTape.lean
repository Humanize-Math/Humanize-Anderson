import Critical.TransitFlatBoard
import Critical.PivotOuter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatBoardTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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

variable (r : Regime C A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*A ≤ 64)

def tape : FlatTape h UnitTorus (Ix) :=
  FlatTape.physical b.grid b.ready r h hg hq b.room (fun k X => b.walk X k)

theorem begins (U F : ℕ → Column → ℝ) :
    let d := b.tape r hg hq
    d.Begins (d.charges U F) :=
  FlatTape.physical_begins b.grid b.ready r h hg hq b.room (fun k X => b.walk X k) U F

theorem times (y : ℝ)
    (hy : y = -Critical.Budget.a * Seed.View.midway β A ∨ y = -β*(2*A)) :
    let d := b.tape r hg hq
    ∃ i ≤ d.plan.J, d.atTime i = y :=
  b.grid.hits y hy

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem fixed_factor {v : State}
    (hv : ‖((0,v,0):Input)‖ ≤ Real.exp (8*A)) {a g : ℝ} (ht : 0 < a) (hp : 0 < g) :
    Shot.flatFactor A a g (fixedColumn a g v) = 1 := by
  unfold Shot.flatFactor
  apply max_eq_left
  rw [fixedColumn_eq ht hp v,norm_neg]
  exact (div_le_one (Real.exp_pos _)).mpr hv

set_option maxHeartbeats 60000 in
theorem fixed_observation {v : State}
    (hv : ‖((0,v,0):Input)‖ ≤ Real.exp (8*A)) (k l : ℕ) :
    let X := fixedColumn (r₀) w.2.1.2.1 v
    b.value k X (b.walk X k) l = ((b.tape r hg hq).motion k X).response l := by
  intro X
  have he := fixed_factor hv (b.grid.fit.pos (Nat.zero_le _)) hg
  have eq : FlatTape.perturbation b.grid b.ready h (fun _ => b.walk X k) k X =
      FlatTape.perturbation b.grid b.ready h (fun X => b.walk X k) k X := by
    unfold FlatTape.perturbation
    rfl
  change _ = (FlatTape.perturbation b.grid b.ready h (fun X => b.walk X k) k X).response l
  funext z
  rw [value,eq]
  exact (congrArg (fun c : ℝ => c •
    (FlatTape.perturbation b.grid b.ready h (fun X => b.walk X k) k X).response l z) he).trans (one_smul _ _)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

