import Critical.TangentDuoSpinFresh
import Critical.TangentDuoSpinHigh
import Critical.AnnulusFreeCellForm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinLiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinLiftSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinLiftBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even

def spinShift (i : ℕ) (X : Column) :=
  (∫ z, b.spinEarlier i X z ∂ν₀) - ((s.flat_shot b.grid i)).expected h (r₀) X

def spinForm (i : ℕ) (x : UnitTorus) : Op →L[ℝ] ℝ :=
  ((s.flat_shot b.grid i)).cellForm h (h.observation_time ((s.flat_shot b.grid i)).bound ((s.flat_shot b.grid i)).arc)
    (Real.exp_pos (b.grid.atTime i)) (ℓ₀) x

def spinFull (i : ℕ) (X : Column) (x : UnitTorus) (z : ℕ → Ω) :=
  b.spinForm i x (b.spinDirection i X z) - b.spinForm i x (b.spinShift i X)

theorem spin_center_eq (i : ℕ) (X : Column) (z : ℕ → Ω) (hz : z ∈ h.safe ((level) i)) :
    b.spinDirection i X z - b.spinShift i X = b.spinCentered i X z := by
  rw [b.spin_direction_on i X z hz,spinShift,sub_sub_sub_cancel_right]
  rfl

theorem spin_read_eq (i : ℕ) (X : Column) (x : UnitTorus) (z : ℕ → Ω)
    (hz : z ∈ h.safe ((level) i)) :
    b.spinFull i X x z = b.terminalReading i X x z := by
  rw [spinFull,← map_sub,b.spin_center_eq i X z hz]
  have he : ((s.flat_shot b.grid i)).blockRow h (r₀) X (b.terminalValue i X (b.terminalWalk X i) ((level) i)) =
      b.spinEarlier i X := funext (b.full_row i X ((s.flat_shot b.grid i)))
  unfold terminalReading Shot.cellReading
  rw [he]
  rfl

theorem spin_operator_tail {Y : ℝ} (hh : b.SpinSharp i X Y) :
    Capped (ν₀) 256 (fun z => b.spinDirection i X z - b.spinShift i X)
      ((4/β^2 / (b.front i).S)*(9*Y)) := by
  let v := (forward (r₀) w.2.1.2.1 X)
  let a := b.front i
  let Z := fun z => ((s.flat_shot b.grid i)).forwardMap h (r₀) z X
  let F := b.spinEarlier i X
  let G := h.safe ((level) i)
  let D := 4/β^2 / a.S
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  have hs : a.S ≤ 1 := h.observation_time ((s.flat_shot b.grid i)).bound ((s.flat_shot b.grid i)).arc
  have ha := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hv' : 0 ≤ kineticCost s*‖v‖ := mul_nonneg (kineticCost_nn s) (norm_nonneg _)
  have hy : 0 ≤ Y := hv'.trans hh.kinetic
  have hK : kineticCost s*‖kinetic v.2.1‖ ≤ Y :=
    (mul_le_mul_of_nonneg_left hv (kineticCost_nn s)).trans hh.kinetic
  have hF : Capped ν₀ 256 F (D*(3*Y)) := by
    have hf : Capped ν₀ 256 F (D*(Y+(Y+Y))) := by
      refine (hh.tangent.sub hh.motion (by decide)).affine (by decide) hy hd ?_
      filter_upwards with z
      have he : h.correctedJet ((b.terminalMotion i X).response ((level) i)) ((Shot.factor A (r₀) w.2.1.2.1 X))
          ((level) i) v z = h.tangentJet ((level) i) z v - b.spinU i X z := by
        unfold Room.correctedJet spinU
        rw [← IsScalarTower.algebraMap_smul ℂ ((Shot.factor A (r₀) w.2.1.2.1 X))]
        rfl
      unfold F spinEarlier earlierMark earlierJet
      rw [he]
      refine (Reading.sandwich_budget a z hs (h.bounded ((s.flat_shot b.grid i)).bound (restore W z))
        v.2.1 _).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add hK le_rfl) hd
    exact hf.mono (mul_le_mul_of_nonneg_left (by linarith only) hd)
  have hZ₀ : Capped ν₀ 256 Z (D*(Y+Y)) := by
    refine hh.tangent.affine (by decide) hy hd ?_
    filter_upwards with z
    refine (Reading.sandwich_budget a z hs (h.bounded ((s.flat_shot b.grid i)).bound (restore W z))
      v.2.1 (h.tangentJet ((level) i) z v)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add hK le_rfl) hd
  have hZ : Capped ν₀ 256 (Gᶜ.indicator Z) (D*(3*Y)) := by
    refine (hZ₀.mono (mul_le_mul_of_nonneg_left (by linarith only [hy]) hd)).major ?_
    filter_upwards with z
    change ‖Gᶜ.indicator Z z‖ ≤ ‖Z z‖
    by_cases hz : z ∈ Gᶜ
    · rw [indicator_of_mem hz]
    rw [indicator_of_not_mem hz,norm_zero]
    exact norm_nonneg _
  have hu : (fun z => b.spinDirection i X z - b.spinShift i X) =
      fun z => (F z - ∫ b, F b ∂ν₀) - Gᶜ.indicator Z z := by
    funext z
    let U := turnArm a z (b.spinU i X z)
    have h₁ : F z = Z z + U := (b.full_row i X ((s.flat_shot b.grid i)) z).symm
    rw [h₁]
    change (G.indicator Z z - ((s.flat_shot b.grid i)).expected h (r₀) X + U) -
      ((∫ b, F b ∂ν₀) - ((s.flat_shot b.grid i)).expected h (r₀) X) = _
    by_cases hz : z ∈ G
    · rw [indicator_of_mem hz,indicator_of_not_mem (show z ∉ Gᶜ from fun h => h hz)]
      abel
    rw [indicator_of_not_mem hz,indicator_of_mem (show z ∈ Gᶜ from hz)]
    abel
  rw [hu]
  refine ((hF.center (by decide)).sub hZ (by decide)).mono ?_
  unfold D a
  exact le_of_eq (by ring)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
