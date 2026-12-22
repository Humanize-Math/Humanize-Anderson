import Critical.TangentDuoSpinDiffer
import Critical.TangentDuoSpinLocal
import Critical.SpatialRestartOrbitTerminalRare
import Critical.AnnulusFreeClippedLocal
import Critical.AnnulusFreeClippedRoom

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinClipsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinClipsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinClipsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even



def spinSignal (i : ℕ) (X : Column) (x : UnitTorus) (z : ℕ → Ω) :=
  b.spinForm i x (b.spinDirection i X z)

def spinSaved (hi : i < endIndex) (X : Column) (t : UnitTorus)
    (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) (r : ℝ) : Prop :=
  let Z := h.safe ((level) i)
  Capped ((Twin.law (ν₀) (b.spin_local_le hi t j)).restrict (Z ×ˢ Z)) 128
    (fun p => b.spinForm i (tile t j) (b.spinEarlier i X p.1 -
      b.spinEarlier i X p.2)) r

def spinUncut (hi : i < endIndex) (X : Column) (t : UnitTorus)
    (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) :=
  (ν₀)[b.spinSignal i X (tile t j) | b.spinLocal hi t j]

theorem spin_clips (hi : i < endIndex) (t : UnitTorus)
    (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    (hb : SpinBudget (h:=h)) (hq : Shortage A θ D₀)
    (ht : θ ≤ 1/100000000) (hlarge : 4096 ≤ FreeSum.allowance A θ)
    (hH : 0 ≤ H)
    (hr : Bound ((ν₀).restrict (h.safe ((level) i))) 128 (b.terminalReading i X (tile t j))
      (cellPrice A D₀ * (2*(load₀).D i X + Board.reserve A H)))
    {Y T : ℝ} (hh : b.SpinSharp i X Y)
    (hp : (ν₀).real b.goodᶜ ≤ Real.exp (-256*T))
    (hcost : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-T) ≤ A^(-1/7:ℝ)*H)
    (hw : b.spinSaved hi X t j (A^(-1/7:ℝ)*H))
    (hv : b.clip_test i X (tile t j)) :
    let r := A^(-1/7:ℝ)*H
    let R := (load₀).D i X + Board.reserve A H/2
    let G := b.spinUncut hi X t j
    Bound ν₀ 128 G (FreeSum.allowance A θ*R/8) ∧
      Bound ν₀ 128 (fun z => b.spinSignal i X (tile t j) z - G z) (3*r) ∧
      Bound ν₀ 2 (fun z => G z - Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z)
        ((A^θ)⁻¹*R) := by
  intro r R G
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos _ _ _ _
  let Y' := b.spinFull i X (tile t j)
  let F := (b.terminalWalk X (i+1) i).read (tile t j)
  have hF : Measurable F :=
    (b.terminalWalk X (i+1) i).measured.comp (measurable_const.prodMk measurable_id)
  have hD₀ : 0 ≤ (load₀).D i X := ENNReal.toReal_nonneg
  have h₀' := clipped_room hq hlarge ht hD₀ hH
  let L := b.spinForm i (tile t j)
  let D := 9*(Shot.readingCost (ℓ₀)*(4/β^2))*Y
  have hD' : (D+D)*Real.exp (-T) ≤ r := by
    refine le_trans (le_of_eq ?_) hcost
    unfold D
    ring
  have hY : Bound ν₀ 256 Y' D := by
    have hc' := b.spin_form_tail i hb hi.le hh L
      (fun T => (s.flat_shot b.grid i).cube_cost h
        (h.observation_time (s.flat_shot b.grid i).bound (s.flat_shot b.grid i).arc)
        (Real.exp_pos (b.grid.atTime i)) (ℓ₀) T (tile t j)) (Shot.readingCost_pos _)
    simpa only [Y',spinFull,L,sub_eq_add_neg] using hc'
  let S := h.safe ((level) i)
  have hS : MeasurableSet S := h.safe_meas (s.flat_shot b.grid i).bound
  have hS' := (measureReal_mono (Set.compl_subset_compl.mpr (b.safe i))).trans hp
  have hX : Bound ((ν₀).restrict S) 128 Y' (2*cellPrice A D₀*R) := by
    refine (hr.major (hY.measured.mono_measure Measure.restrict_le_self) ?_).mono ?_
    · filter_upwards [ae_restrict_mem hS] with z hz
      exact le_of_eq (by rw [show Y' z = _ from b.spin_read_eq i X (tile t j) z hz])
    unfold R
    exact le_of_eq (by ring)
  have hd := b.spin_direction_zero hi.le X hb L
  have h₁ : Bound ν₀ 128 G (2*(2*cellPrice A D₀*R+r)) ∧
      Bound ν₀ 128 (fun z => b.spinSignal i X (tile t j) z - G z) (3*r) := by
    refine Twin.conditional_row (a:=-L (b.spinShift i X))
      (b.spin_local_le hi t j) hd.1 hd.2 ?_ hS hS' hD' ?_ ?_
    · simpa only [Y',spinFull,L,sub_eq_add_neg] using hY
    · simpa only [Y',spinFull,L,sub_eq_add_neg] using hX.capped
    refine Capped.major hw ?_
    filter_upwards [ae_restrict_mem (hS.prod hS)] with z hz
    unfold spinSignal
    rw [b.spin_direction_on i X z.1 hz.1,
      b.spin_direction_on i X z.2 hz.2,←map_sub,sub_sub_sub_cancel_right]
  refine ⟨h₁.1.mono h₀'.1,h₁.2,?_⟩
  have hF' : F =ᵐ[ν₀] b.good.indicator (fun z => Shot.trim A (Y' z/c)) := by
    filter_upwards [b.terminal_row_formula X (Nat.lt_succ_self i)] with z hz
    unfold F
    rw [hz (tile t j)]
    by_cases hz' : z ∈ b.good
    · rw [Set.indicator_of_mem hz',Set.indicator_of_mem hz']
      simp only [Y',c,b.spin_read_eq i X (tile t j) z (b.safe i hz')]
    rw [Set.indicator_of_not_mem hz',Set.indicator_of_not_mem hz']
  obtain ⟨U,hU,hτ,hu⟩ := hv
  have hclip := Shot.clipped_second hY b.measured hp
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.pos)
      (Real.exp_pos _).le).trans hD') hF hF' hc
      (hX.mono_measure (Measure.restrict_mono (b.safe i) le_rfl)) hU hτ
      (fun z hz => by rw [show Y' z = _ from b.spin_read_eq i X (tile t j) z (b.safe i hz)]; exact hu z hz)
  have hfi : Integrable F (ν₀) :=
    (integrable_const (Real.exp (10*A))).mono' hF.aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using
        (b.terminalWalk X (i+1) i).bound (tile t j) z)
  exact (Twin.projected_clipping (b.spin_local_le hi t j)
    (by decide : (2:ℕ) ≠ 0) (b.spin_conditional hi X t j) hd.1 hd.2 hfi
    (d:=L (b.spinShift i X)) hclip).mono h₀'.2

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
