import Critical.TangentDuoSpinCenter
import Critical.TangentDuoSpinScreen
import Critical.TangentDuoSpinReal
import Critical.AnnulusFreeRecord
import Critical.AnnulusFreeRecoveryScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinFieldsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinFieldsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinFieldsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_span (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) :
    ((b.grid.cells ⟨i,hi⟩):ℝ)*(b.turnView hi hl hu).w ≤ 2*Real.exp 1*A^θ := by
  let a := b.grid.scale i
  have ha : 0 < a := Real.exp_pos _
  have hn : (0:ℝ) ≤ (b.grid.cells ⟨i,hi⟩) := Nat.cast_nonneg _
  have h₀ := (div_le_iff₀ ha).mp (b.grid.ratio hi).2
  change ((b.grid.cells ⟨i,hi⟩):ℝ)*b.grid.scale (i+1) ≤ _
  refine (mul_le_mul_of_nonneg_left h₀ hn).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (b.turn_spacing hi).2
    (mul_nonneg (Real.exp_pos (1:ℝ)).le (Real.rpow_nonneg s.pos.le θ))
  change ((b.grid.cells ⟨i,hi⟩):ℝ)*a*(Real.exp 1*A^θ) ≤ _ at h₁
  linarith only [h₁]

/-- Local signal and derivative costs for a terminal rotation. -/
structure SpinSupply (hi : i < endIndex) [NeZero ((b.grid.cells ⟨i,hi⟩))] (X : Column) (H : ℝ) (t : UnitTorus) : Prop where
  primitive : ∀ j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)), Bill ν₀ (fun z =>
    ‖Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t j z‖)
    ((K₀)*((load₀).D i X + Board.reserve A H/2))
  signal : FreeSum.Row (OffBall.regions W).completed t (((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ)))
    ((Q₀)*((load₀).D i X + Board.reserve A H/2)/8)
    (fun (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) (z : ℕ → Ω) => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z)
  noise : FreeSum.Row (OffBall.regions W).completed t (((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ))) (Q₀) (b.spinNoise hi t)

def SpinProjected (hi : i < endIndex) (X : Column) (g H : ℝ) : Prop :=
  ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    let v := b.turnView hi hl hu
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ E : Set (ℕ → Ω), MeasurableSet E → (∀ᵐ z ∂ν₀, z ∈ E) →
      ∃ e : Response (ν₀) ((b.grid.cells ⟨i,hi⟩)) (D₁),
        e.Y = (fun (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) (z : ℕ → Ω) => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z) ∧
        e.primitive = (fun (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) (z : ℕ → Ω) => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t j z) ∧
        e.basis = b.spinBasis hi t ∧
        ∃ f : Fitted (OffBall.regions W) E t (c₁)
          ((load₀).D i X + Board.reserve A H/2) g (b.spinDen i)
          ((Board.reserve A H/2)/(2+4*v.envelope)) (K₀) H (b.ready.cells ⟨i,hi⟩)
          v (b.spinNoise hi t) e (b.spinRead i X) (b.turnTest i)
          (h.safe ((level) (i+1))) (b.spinBackground i)
          (b.spinDirection i X), f.ℓ = D₀*Real.log A

def SpinReceipt (hi : i < endIndex) (X : Column) (H : ℝ) : Prop :=
  ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    let v := b.turnView hi hl hu
    let R := (load₀).D i X + Board.reserve A H/2
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      let G := fun (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) (z : ℕ → Ω) => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z
      ∃ Y : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)) → (ℕ → Ω) → ℝ, FreeSum.Row (OffBall.regions W).completed t (((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ))) ((Q₀)*R/8) Y ∧
        (∀ j, eLpNorm (fun z => Y j z - G j z) 2 (ν₀) ≤ ENNReal.ofReal ((A^θ)⁻¹*R)) ∧
        (∀ j, Measurable (fun z => v.cellMean (D₀*Real.log A) t (b.spinRead i X z) j) →
          Bill ((ν₀).restrict (h.safe ((level) (i+1)))) (fun z =>
            v.cellMean (D₀*Real.log A) t (b.spinRead i X z) j - Y j z)
            (((Board.reserve A H/2)/(2+4*v.envelope))/8))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
