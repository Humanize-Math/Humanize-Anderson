import Critical.AnnulusFreeTerminalPrecise
import Critical.AnnulusFreeRarePatches
import Critical.TangentDuoSpinSheets

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeTerminalPatchesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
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
local instance freeTerminalPatchesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeTerminalPatchesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even


def spinGap (hi : i < endIndex) (X : Column) (v : View (b.grid.cells ⟨i,hi⟩) A θ)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (z : ℕ → Ω) :=
  Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z - v.raw t (b.spinDirection i X z) j

structure SpinGapTest (hi : i < endIndex) (X : Column) (v : View (b.grid.cells ⟨i,hi⟩) A θ)
    (t : UnitTorus) (H : ℝ) : Prop where
  background : DistantRows (OffBall.regions W) t (fun j z => v.raw t (b.spinBackground i z) j)
    A (A^2) (Real.exp (-14*A))
  missing : ∀ j, Bound ν₀ 2 (fun z => b.spinSignal i X (tile t j) z -
    v.raw t (b.spinDirection i X z) j) (A^(-61:ℝ)*H)
  window : ∀ (h : ∀ s, (OffBall.regions W).info s ≤ (inferInstance : MeasurableSpace (ℕ → Ω)))
      (j k : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)),
    A^12 < FreeSum.separation t j k →
    Bound (refreshed (OffBall.regions W) (tile t j) (tile t k) h) 2
      (fun z => b.spinGap hi X v t j z.1 - b.spinGap hi X v t j z.2)
      (Real.exp (-14*A)*H)

theorem spin_gap_budget (hi : i < endIndex) {v : View (b.grid.cells ⟨i,hi⟩) A θ}
    [NeZero (b.grid.cells ⟨i,hi⟩)]
    (hb : SpinBudget (h:=h)) (hq : Shortage A θ D₀)
    (ht : θ ≤ 1/100000000) (hn : 64 ≤ A) (hh : 0 ≤ H)
    (hr : ∀ t, Bound ((ν₀).restrict (h.safe ((level) i))) 128 (b.terminalReading i X t)
      (cellPrice A D₀ * (2*(load₀).D i X + Board.reserve A H)))
    {Y T : ℝ} (hy : b.SpinSharp i X Y)
    (hp : (ν₀).real b.goodᶜ ≤ Real.exp (-256*T))
    (hcost : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-T) ≤ A^(-63:ℝ)*H)
    (hM : 1 ≤ D₀) (hg : 1 ≤ g*(2*A))
    (hscale : RareVolume A) (hord : ((b.grid.cells ⟨i,hi⟩):ℝ) ≤ Real.exp (2*A))
    (hlarge : 4*A^260 ≤ Real.exp A)
    (hnear : b.SpinPrecise hi X H) (hD : (load₀).D i X ≤ H)
    (hclip : b.StrictClips X i)
    (hgap : ∀ᵐ t ∂(volume : Measure UnitTorus), b.SpinGapTest hi X v t H) :
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      TwinBudget (OffBall.regions W) t (b.spinGap hi X v t)
        (fun j z => v.raw t (b.spinBackground i z) j) ((g*H/A^6)/4) := by
  filter_upwards [b.spin_precise_saved hi ht hq hM hh hnear,hgap] with t hs hu
  have hN := zero_lt_one.trans_le hq.large
  refine rare_budget hn le_rfl hlarge hscale hord hh hg ⟨?_,hu.window⟩ hu.background
  intro j
  have h₁ := b.spin_short hi t j hb hq ht hn hh (hr _) hy hp hcost (hs j) (hclip _) hD
  have h₂ := (hu.missing j).sub h₁ (by decide)
  have he : A^(-61:ℝ)*H + A^(-62:ℝ)*H ≤ A^(-60:ℝ)*H := by
    have hu := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hq.large (by norm_num : (-62:ℝ) ≤ -61)) hh
    rw [show (-60:ℝ) = 1+(-61:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one]
    have h₁' : 0 ≤ A^(-61:ℝ)*H := by positivity
    linarith only [hu,h₁',mul_le_mul_of_nonneg_right hn h₁']
  simpa only [spinGap,sub_sub_sub_cancel_left] using h₂.mono he

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
