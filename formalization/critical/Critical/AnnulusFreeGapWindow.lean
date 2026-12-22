import Critical.AnnulusFreeGapRefresh
import Critical.AnnulusFreeGapMissing
import Critical.AnnulusFreeRareVersion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000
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
local instance freeGapWindowSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapWindowBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even
local notation "rad" => b.grid.scale i
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance freeGapWindowVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

private theorem gap_window_scale {n : ℕ} (hA : 64 ≤ A) (hh : 0 ≤ H)
    (ho : (n:ℝ) ≤ Real.exp (2*A)) {v : ℝ} (hv : 0 < v) (hw : v⁻¹ ≤ (n:ℝ)^8) :
    ‖-(v⁻¹)‖ * (6*(2*(Real.exp (-31*A)*H))) ≤ Real.exp (-14*A)*H := by
  have h₆ : 12 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
  rw [norm_neg,Real.norm_of_nonneg (by positivity),←mul_assoc (6:ℝ)]
  calc
    _ ≤ Real.exp (2*A)^8 * (Real.exp A*(Real.exp (-31*A)*H)) := by
      exact mul_le_mul (hw.trans (pow_le_pow_left₀ (by positivity) ho 8))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [←Real.exp_nat_mul,←mul_assoc,←mul_assoc,← Real.exp_add,←Real.exp_add]
                norm_num
                ring_nf
                simp

theorem gap_window (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (hA : 64 ≤ A) (hh : 0 ≤ H)
    (hb : SpinBudget (h:=h)) {Y T : ℝ} (hy : b.SpinSharp i X Y)
    (hp : (ν₀).real b.goodᶜ ≤ Real.exp (-256*T))
    (ho : (b.grid.cells ⟨i,hi⟩:ℝ) ≤ Real.exp (2*A))
    (he : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-127*T) ≤ Real.exp (-31*A)*H)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩))
    {r R : ℝ} (hw : 16*(ℓ₀)/(b.grid.cells ⟨i,hi⟩:ℝ) ≤ r) (hr : r < R)
    (hs : let S := h.safe ((level) i)
          let ν := (Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t j) r)).le).restrict (S ×ˢ S)
          ∀ p : Atom, dist p.1 (tile t j) < (1/(b.grid.cells ⟨i,hi⟩:ℝ))/2 →
            Capped ν 2 (fun z =>
              Reading.report (b.front i).positive (b.spinEarlier i X z.1) p -
                Reading.report (b.front i).positive (b.spinEarlier i X z.2) p) (2*(Real.exp (-31*A)*H))) :
    let a := (OffBall.rawInfo W (ball (tile t j) R)).le
    let V := fun z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z -
      (b.turnView hi hl hu).raw t (b.spinDirection i X z) j
    Bound (Twin.law (ν₀) a) 2 (fun z => V z.1 - V z.2) (Real.exp (-14*A)*H) := by
  intro a V
  let L := b.gapStrip hi hl hu t j
  let D := 6*(Shot.readingCost (ℓ₀)*(4/β^2))*Y
  have hK := Shot.readingCost_pos (ℓ₀)
  have hY : 0 ≤ Y := (mul_nonneg (kineticCost_nn s) (norm_nonneg _)).trans hy.kinetic
  have hdir := b.spin_direction_zero hi.le X hb L
  have hz := h.safe_meas (s.flat_shot b.grid i).bound
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (b.safe i))).trans hp
  have hc' : (D+D)*Real.exp (-127*T) ≤ 2*(Real.exp (-31*A)*H) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (he.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
    unfold D
    linarith only [mul_nonneg (mul_nonneg hK (show 0 ≤ 4/β^2 by positivity)) hY]
  have hproj := (OffBall.regions W).mono (closedBall_subset_ball (x:=tile t j) hr)
  have hp' := b.gap_refresh hi hl hu t j (by positivity : 0 ≤ 2*(Real.exp (-31*A)*H))
    (closedBall (tile t j) r) hs
  have ht := Twin.projected_change hproj a hdir.1
    (b.gap_tail hi hb hy L (b.gapStrip_size hi hl hu t j)) hz hw' hc' hp'
  have hv := b.turn_weight hi
  have hx := (ht.scale (-((b.turnWeight hi)⁻¹))).mono (gap_window_scale hA hh ho hv.1 hv.2)
  let F z := L (b.spinDirection i X z)
  have hk (z) : (b.turnWeight hi)⁻¹ * F z = (b.turnView hi hl hu).raw t (b.spinDirection i X z) j := by
    unfold F L
    rw [gapStrip,ContinuousLinearMap.smul_apply,smul_eq_mul,View.rawForm_apply,inv_mul_cancel_left₀ hv.1.ne']
  have hu' := (OffBall.regions W).completed.mono (closedBall_subset_ball (x:=tile t j) hr)
  have hm := Twin.completed_same (r:=OffBall.regions W) (U:=ball (tile t j) R) a
    ((b.spin_window hi X t j hw).mono hu' le_rfl)
  have hV : (fun z : (ℕ → Ω) × (ℕ → Ω) => -((b.turnWeight hi)⁻¹) * (F z.1-F z.2)) =ᵐ[Twin.law (ν₀) a]
      fun z => V z.1 - V z.2 := by
    filter_upwards [hm] with z h'
    unfold V
    rw [h',sub_sub_sub_cancel_left,neg_mul,mul_sub,hk,hk,neg_sub]
  exact ⟨hx.pos,hx.measured.congr hV,(eLpNorm_congr_ae hV.symm).trans_le hx.upper⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
