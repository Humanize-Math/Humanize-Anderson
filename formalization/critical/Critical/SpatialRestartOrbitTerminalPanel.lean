import Critical.SpatialRestartOrbitTerminalGreen
import Critical.AnnulusFreeAssembly


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalPanelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_pos (hi : i < endIndex) : NeZero (b.grid.cells ⟨i,hi⟩) :=
  ⟨(lt_of_lt_of_le (Nat.mul_pos (by decide : (0:ℕ) < 4) b.ready.annulus)
    (b.ready.cells ⟨i,hi⟩)).ne'⟩

private theorem turn_return_continuous (c d : ℂ) (u v : UnitTorusL2) (M P₀ : Op) :
    Continuous (fun T => c * ⟪u,(d • (M * (T - P₀) * M)) v⟫_ℂ) := by
  fun_prop

theorem turn_return_meas (i : ℕ) (X : Column) (x : Atom) :
    AEStronglyMeasurable (b.returnedRow i X x) ((ν₀).restrict (h.safe ((level) (i+1)))) := by
  let a := b.front (i+1)
  let c := b.front i
  let p := s.flat_shot b.grid i
  let P₀ := Reading.projected (p.expected h (r₀) X)
  let f (T : Op) := Reading.report a.positive (Reading.carry a c (T - P₀)) x
  have hf : Continuous f := by
    unfold f Reading.carry Reading.report physicalHeatSmoothedKernel
    exact turn_return_continuous _ _ _ _ _ _
  exact hf.comp_aestronglyMeasurable (b.turn_meas i X)

/-- The offset measurements on a terminal cell, before averaging and charging their error. -/
def TurnRows (r : FreeSum.Regions UnitTorus (ν₀)) (i : ℕ) (X : Column) (g H C : ℝ) : Prop :=
  ∀ hi : i < endIndex,
    letI := b.turn_pos hi
    ∃ (v : View (b.grid.cells ⟨i,hi⟩) A θ) (α : Type) (_ : Fintype α)
      (u : ∀ t, FreeSum.Localized r α t A θ C ((load₀).D i X) g ((load₀).b i X) (b.grid.cells ⟨i,hi⟩)),
      ∀ p : Atom, Measurable (fun z : UnitTorus × (ℕ → Ω) =>
        (u z.1).read (b.ready.cells ⟨i,hi⟩) v p z.2) ∧
        ∃ D : (ℕ → Ω) → ℝ, FreeSum.Bill ((ν₀).restrict (h.safe ((level) (i+1)))) D (Board.reserve A H) ∧
          ∀ᵐ z ∂((ν₀).restrict (h.safe ((level) (i+1)))), ‖b.returnedRow i X p z -
            ((∫ t, (u t).read (b.ready.cells ⟨i,hi⟩) v p z : ℝ):ℂ)‖ ≤ D z

variable {b} {r : FreeSum.Regions UnitTorus (Seed.product P : Measure (ℕ → Ω))}
theorem TurnRows.free (hr : b.TurnRows r i X g H C) (hi : i < endIndex)
    (hC : FreeSum.Clearance A θ C (b.grid.cells ⟨i,hi⟩) (annulus A θ))
    (hp : FreeSum.Price A θ C) (hw : (2:ℝ)*(annulus A θ:ℝ) ≤ A^(θ/2)) (hg : 0 < g)
    (hD : 0 ≤ (load₀).D i X) (hH : 0 ≤ H) (p : Atom) :
    Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128 (b.returnedRow i X p)
      (flatPropagation A θ g ((load₀).D i X) ((load₀).b i X)+Board.reserve A H) := by
  letI := b.turn_pos hi
  obtain ⟨v,α,f,u,he⟩ := hr hi
  obtain ⟨hm,D,hb,hf⟩ := he p
  have ha := localized_represents (b.ready.cells ⟨i,hi⟩) v p hp hw u hm hb hf
  have ha' := s.pos
  exact Bound.capped ⟨by unfold flatPropagation Board.reserve; positivity,
    b.turn_return_meas i X p, ha.bill hC hg
      (fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (b.ready.cells ⟨i,hi⟩) k y)⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
