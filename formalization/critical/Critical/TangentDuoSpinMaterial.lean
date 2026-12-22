import Critical.TangentDuoSpinResponse
import Critical.AnnulusFreeMaterialChecks

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinMaterialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinMaterialSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinMaterialBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i



def spinTotal (hi : i < endIndex) (X : Column) (t : UnitTorus) :=
  FreeSum.whirl (b.ready.cells ⟨i,hi⟩)
    (fun j z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z)
    (b.spinNoise hi t) (b.spinBasis hi t)
    (fun j z => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t j z)
    (b.spinDen i)

theorem spinTotal_meas (hi : i < endIndex) [NeZero (b.grid.cells ⟨i,hi⟩)]
    (t : UnitTorus) (hp : b.SpinSupply hi X H t) :
    StronglyMeasurable (b.spinTotal hi X t) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let G (j k : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (z : ℕ → Ω) :=
    FreeSum.p (b.ready.cells ⟨i,hi⟩) j k •
      (b.spinNoise hi t k z • (c • b.spinGradient hi X t j z) -
        (c * b.spinValue hi X t j z) • b.spinBasis hi t k)
  have he : StronglyMeasurable (fun z => ∑ j, ∑ k, G j k z) := by
    refine Finset.stronglyMeasurable_sum _ fun j _ => Finset.stronglyMeasurable_sum _ fun k _ => ?_
    exact (((hp.noise.centered.measured k).stronglyMeasurable.smul
      ((b.spin_primitive_strong hi X t j).const_smul c)).sub
        ((hp.signal.centered.measured j).stronglyMeasurable.smul
          (show StronglyMeasurable (fun _ : ℕ → Ω => b.spinBasis hi t k) from stronglyMeasurable_const))).const_smul (FreeSum.p (b.ready.cells ⟨i,hi⟩) j k)
  exact he.const_smul (b.spinDen i)⁻¹

def SpinMaterial (hi : i < endIndex) (X : Column) (g H : ℝ) : Prop :=
  ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    let v := b.turnView hi hl hu
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ E : Set (ℕ → Ω), MeasurableSet E → (∀ᵐ z ∂ν₀, z ∈ E) →
      CheckReadings (OffBall.regions W) E t (D₀*Real.log A) (c₁)
        ((load₀).D i X + Board.reserve A H/2) g
        ((Board.reserve A H/2)/(2+4*v.envelope)) (K₀) H v
        (fun j z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z)
        (fun j z => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t j z)
        (b.spinBasis hi t) (b.spinRate hi t) (b.spinRead i X) (b.turnTest i)
        (h.safe ((level) (i+1))) (b.spinBackground i)
        (b.spinDirection i X) (b.spinTotal hi X t)

theorem spin_projected (hi : i < endIndex) (hm : MovingProbes m) (hc : h.FrozenMatch)
    (hs : b.SpinPreserved) (hD : 0 < D₀) (hq : Shortage A θ D₀)
    (hg : 0 ≤ g) (ht : letI := b.turn_pos hi; ∀ t, b.SpinSupply hi X H t)
    (hr : b.SpinMaterial hi X g H) : b.SpinProjected hi X g H := by
  intro hl hu
  letI := b.turn_pos hi
  filter_upwards [hr hl hu] with t hx
  intro E hE he
  let R := (c₁)*Real.log A/(b.grid.cells ⟨i,hi⟩:ℝ)
  have hc' : 0 ≤ (K₀)/8*g := mul_nonneg (div_nonneg (zero_le_one.trans hq.low) (by norm_num)) hg
  let e := b.spinResponse hm hc hs hi X t hE he R hc'
  refine ⟨e,rfl,rfl,rfl,?_⟩
  have hp : CheckReadings (OffBall.regions W) E t (D₀*Real.log A) (c₁)
      ((load₀).D i X + Board.reserve A H/2) g
      ((Board.reserve A H/2)/(2+4*(b.turnView hi hl hu).envelope)) (K₀) H
      (b.turnView hi hl hu) e.Y e.primitive e.basis (b.spinRate hi t)
      (b.spinRead i X) (b.turnTest i) (h.safe ((level) (i+1))) (b.spinBackground i)
      (b.spinDirection i X) (b.spinTotal hi X t) := hx E hE he
  refine hp.fitted (b:=e) rfl rfl hE he (fun U => (OffBall.rawInfo W U).le)
    (mul_pos hD (zero_lt_one.trans_le hq.scale)) ?_ (b.spinTotal_meas hi t (ht t))
  rw [abs_of_pos hD]
  nlinarith only [hq.scale,mul_nonneg hD.le (zero_le_one.trans hq.scale)]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
