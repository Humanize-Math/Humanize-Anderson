import Critical.TangentDuoSpinLift
import Critical.AnnulusFreeMaterial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinMovedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinMovedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinMovedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even


variable {x : UnitTorus} (π : Coupling W (shiftNoise x))
def SpinMoves (i : ℕ) (X : Column) : Prop :=
  ∀ᵐ z ∂π.law, shiftBundle ((last)+1) x ((b.terminalMotion i X).perturb.average volume z.1) =
    (b.terminalMotion i X).perturb.average volume z.2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem physical_transfer (hm : MovingProbes m) (i : ℕ) :
    ∀ᵐ z ∂π.law, ∀ u : D₁, ∀ f : UnitTorusL2,
      h.jointRate (π₁) ((level) i) z.2 (shiftBundle ((last)+1) x u)
        (torusTranslationIsometry x f) =
      torusTranslationIsometry x (h.jointRate (π₁) ((level) i) z.1 u f) := by
  let p := s.flat_shot b.grid i
  filter_upwards [h.moved_rate π (coord ((last)+1)) hm p.bound] with z hz
  exact fun u => hz u _ (bundle_coord u x)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem arm_transfer (hm : MovingProbes m) (i : ℕ) :
    ∀ᵐ z ∂π.law, ∀ u : D₁, ∀ f : UnitTorusL2,
      b.turnTest i z.2 (shiftBundle ((last)+1) x u) (torusTranslationIsometry x f) =
      torusTranslationIsometry x (b.turnTest i z.1 u f) := by
  let p := s.flat_shot b.grid i
  filter_upwards [b.physical_transfer π hm i,h.moved_data π] with z hz ha
  have he (f) : (b.front i).G z.2 (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((b.front i).G z.1 f) := ha.inverse hm p.bound p.arc f
  intro u f
  let R := (b.front i).G
  let c : ℂ := (((b.front i).base^2)⁻¹:ℝ)
  change c • (R z.2 (h.jointRate (π₁) ((level) i) z.2 (shiftBundle _ x u)
      (R z.2 (torusTranslationIsometry x f)))) =
      torusTranslationIsometry x (c • (R z.1 (h.jointRate (π₁) ((level) i) z.1 u (R z.1 f))))
  dsimp only [R]
  rw [he,hz,he,map_smul]

variable {b π}

theorem SpinMoves.current (hm : MovingProbes m) (hc : h.FrozenMatch)
     (hh : b.SpinMoves π i X) :
    ∀ᵐ z ∂π.law, ∀ f : UnitTorusL2,
      b.spinEarlier i X z.2 (torusTranslationIsometry x f) =
        torusTranslationIsometry x (b.spinEarlier i X z.1 f) := by
  let p := s.flat_shot b.grid i
  let v := forward (r₀) w.2.1.2.1 X
  filter_upwards [hh,h.affine_move π b.room hm p.bound hc,h.moved_data π,
    b.physical_transfer π hm i] with z hz hr ha hu
  have he (f) : b.spinU i X z.2 (torusTranslationIsometry x f) =
      torusTranslationIsometry x (b.spinU i X z.1 f) := by
    let a := Shot.factor A (r₀) w.2.1.2.1 X
    let Y := (b.terminalMotion i X).perturb.average volume
    change (a • h.jointRate (π₁) ((level) i) z.2 (Y z.2)) (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((a • h.jointRate (π₁) ((level) i) z.1 (Y z.1)) f)
    change shiftBundle ((last)+1) x (Y z.1) = Y z.2 at hz
    rw [← hz,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hu,
      ← Complex.coe_smul,← Complex.coe_smul,map_smul]
  intro f
  unfold spinEarlier earlierMark
  refine Shot.sandwich_move (b.front i) z.1 z.2 v.2.1 x (ha.inverse hm p.bound p.arc) ?_ f
  intro g
  have hv : h.tangentJet ((level) i) z.2 v (torusTranslationIsometry x g) =
      torusTranslationIsometry x (h.tangentJet ((level) i) z.1 v g) := hr v g
  have hu₁ (z : ℕ → Ω) : b.earlierJet i X v (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i) z =
      h.tangentJet ((level) i) z v - b.spinU i X z := by
    unfold earlierJet Room.correctedJet spinU
    rw [← IsScalarTower.algebraMap_smul ℂ (Shot.factor A (r₀) w.2.1.2.1 X)]
    rfl
  rw [hu₁,hu₁]
  change (h.tangentJet ((level) i) z.2 v - b.spinU i X z.2) (torusTranslationIsometry x g) =
    torusTranslationIsometry x ((h.tangentJet ((level) i) z.1 v - b.spinU i X z.1) g)
  simp only [ContinuousLinearMap.sub_apply,he,map_sub]
  rw [hv]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
