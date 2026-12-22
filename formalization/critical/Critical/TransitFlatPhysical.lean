import Critical.TransitFlatPerturbation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance terminalTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {h : s.Room w} {Γ I : Type} [MeasurableSpace Γ]


variable [StandardBorelSpace Ω] [Nonempty Ω]


namespace FlatTape
variable (p : FlatGrid A β θ) {D₀ : ℝ}
    (hr : Prepared p.cells (annulus A θ) A (Tangent.Radii.window A D₀))
local notation "Ix" => Tag p.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
variable (r : Regime C A θ) (h : s.Room w)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*A ≤ 64)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (Y : ℕ → Column → Board.Rows Ω A)

def physical : FlatTape h UnitTorus (Ix) :=
  assemble p r hg hq hw (fun k => perturbation p hr h (Y k) k)
    (fun k => measured_cost p hr h (Y k) k)

def charges {h : s.Room w} (d : FlatTape h Γ I) (U F : ℕ → Column → ℝ) : Gauge.Bounds where
  D i X := (d.depth i X).toReal
  U := U
  F i := if i = 0 then Shot.firstFourth ((d.shot 0).pairedSymbol h d.around d.start) d.start else F i

theorem physical_begins (U F : ℕ → Column → ℝ) :
    let d := physical p hr r h hg hq hw Y
    d.Begins (d.charges U F) := by
  intro d
  refine ⟨⟨θ,p.fit,rfl⟩,fun X => ?_,?_⟩
  · exact .of_forall fun z => congrFun (initial_zero p hr h (Y 0) X _) z
  · simp only [charges,if_true]

theorem physical_times (y : ℝ)
    (hy : y = -Critical.Budget.a * Seed.View.midway β A ∨ y = -β*(2*A)) :
    let d := physical p hr r h hg hq hw Y
    ∃ i ≤ d.plan.J, d.atTime i = y :=
  p.hits y hy

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
