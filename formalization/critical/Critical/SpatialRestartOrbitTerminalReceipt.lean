import Critical.SpatialRestartOrbitTerminalPaid
import Critical.SpatialRestartOrbitTerminalFee
import Critical.SpatialRestartOrbitTerminalMaximum
import Critical.SpatialRestartOrbitTerminalSupport
import Critical.SpatialRestartOrbitTerminalWide
import Critical.TransitArcGreenAbsorb
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalReceiptInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows

/-- Spatial estimates for the Green operator with a single noise derivative.
The terminal clock enters only through the contact and the choice of cells. -/
def SpinPatterns (i : ℕ) (g : ℝ) : Prop :=
  ∀ (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    let v := b.turnView hi hl hu
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∃ (κ Y : ℝ) (hκ : 0 < κ),
        decayPrice (div_pos hκ (by norm_num : (0:ℝ) < 128)) ≤ A ∧
        24 ≤ κ*D₀ ∧ 0 ≤ Y ∧ Y ≤ A/16 ∧ Y ≤ Q₀ ∧
        ∃ S : Set (ℕ → Ω), MeasurableSet S ∧
          (ν₀).real S ≤ Real.exp (-256*((historyExponent m+62)*A)) ∧
          ∀ᵐ z ∂ν₀, z ∉ S → v.Pattern t D₀ g κ Y (b.turnTest i z)

private theorem spin_section {U Z E : Type} [MeasurableSpace U] [MeasurableSpace Z]
    [TopologicalSpace E] (f : U → Z → E) (hf : StronglyMeasurable (Function.uncurry f))
    (t : U) : StronglyMeasurable (f t) :=
  hf.comp_measurable (show Measurable (fun z : Z => (t,z)) from measurable_const.prodMk measurable_id)

theorem spin_rates (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (hθ : 0 ≤ θ) (hn : 1 ≤ A) (hr : 1 ≤ Real.log A) (hg : 0 < g) (hM : 1 ≤ D₀)
    (hc : Clearance A θ (c₁) (b.grid.cells ⟨i,hi⟩) (L₁))
    (hk : FreeSum.colours (FreeSum.depth A (c₁))^2 ≤ Q₀)
    (hd₀ : g/4 ≤ |b.spinDen i|)
    (hR : 0 ≤ ((load₀).D i X + Board.reserve A H/2))
    (hR' : (load₀).D i X + Board.reserve A H/2 ≤ 2*(H/9))
    (h₁ : Reading.report_bound.choose ≤ A)
    (h₂ : (Room.motionBudget s:ℝ)*‖h.combined (π₁) ((level) i)‖ ≤ (β/2)^2 * Shot.speed m A)
    (ha : annularGain A 128 ≤ Real.exp (13*A))
    (hf : |Shot.factor A (r₀) w.2.1.2.1 X| ≤ H/9)
    (hc₀ : b.SpinChecks i X g H (c₁))
    (h₀ : b.SpinPatterns i g) (p : Atom) :
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩),
      dist p.1 (tile t j) < (1/(b.grid.cells ⟨i,hi⟩:ℝ))/2 →
        Bound ν₀ 128 (fun z => (1/(b.grid.cells ⟨i,hi⟩:ℝ))^6*
          ((b.turnView hi hl hu).kernel (b.turnTest i z (b.turnStep i X t z)) p).re) H := by
  letI := b.turn_pos hi
  have hu₀ := b.spin_beams_radius hi hr
  have hkick := hc₀ hi hl hu p
  refine FreeSum.Checks.spin_price (M:=D₀) (N:=A) (θ:=θ)
    (l:=(last)+1) (L:=(L₁)) (n:=b.grid.cells ⟨i,hi⟩)
    (I:=b.spinBasis hi) (Y:=b.spinValue hi X) (T:=b.spinGradient hi X)
    (Z:=b.spinNoise hi) (v:=b.turnView hi hl hu) (F:=b.turnTest i) (p:=p)
    (D:=b.spinRead i X) (S:=h.safe ((level) (i+1))) (X:=b.turnStep i X) (H:=H) (A:=historyExponent m)
    hkick hθ hn hg hM hc hk hd₀ hR hR' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h₀ hi hl hu
  · exact (fun u k => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (b.ready.cells ⟨i,hi⟩) k u)
  · exact (fun t l => b.spin_inside hi X t l (hu₀.trans (div_le_self hc.width.le (by norm_num))))
  · exact (fun t => b.spin_beams_basis hi t hr)
  · exact (fun t => b.spin_beams_primitive hi X t hr)
  · exact (b.turn_maximum hi hl hu h₁ h₂ p)
  · exact (fun t => b.turnStep_256 i X t ha hf)
  · exact b.turnTest_meas i
  · exact spin_section _ (b.turnStep_strong i X)
  · exact (b.spin_step hi X)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
