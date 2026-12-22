import Critical.AnnulusFreeGapBand
import Critical.AnnulusFreeGapRounding
import Critical.TangentDuoSpinUntilt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapMissingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance freeGapMissingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapMissingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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
local instance freeGapMissingVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem gap_tail (hi : i < endIndex) (hb : SpinBudget (h:=h))
    {Y : ℝ} (hy : b.SpinSharp i X Y)
    (L : Op →L[ℝ] ℝ)
    (hL : ∀ T, ‖L T‖ ≤ Shot.readingCost (ℓ₀)*(b.front i).S*‖T‖) :
    Bound ν₀ 256 (fun z => L (b.spinDirection i X z) + L ((s.flat_shot b.grid i).expected h (r₀) X))
      (6*(Shot.readingCost (ℓ₀)*(4/β^2))*Y) := by
  have ha := (b.front i).positive
  have hβ := q.beta
  have hK := Shot.readingCost_pos (ℓ₀)
  have hdir := b.spin_direction_zero hi.le X hb L
  refine (((b.spin_unshifted_tail hy).weighted (mul_nonneg hK ha.le) ?_).bound
    (hdir.1.aestronglyMeasurable.add aestronglyMeasurable_const)).mono ?_
  · filter_upwards with z
    simp only [Pi.add_apply, ← map_add]
    exact hL _
  exact le_of_eq (by field_simp;ring)

theorem gap_missing (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (hA : 128 ≤ A) (hh : 0 ≤ H) (hD : (load₀).D i X ≤ H)
    (hr : Real.exp (-β*A) ≤ A^(-80:ℝ))
    (hℓ : 0 ≤ ℓ₀) (hℓ' : ℓ₀ ≤ A)
    (hs : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H
      (2*historyExponent m+60))
    (hc : s.Account (Real.exp (2*A)))
    (hre : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hμ : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hb : SpinBudget (h:=h)) {Y T : ℝ} (hy : b.SpinSharp i X Y)
    (hp : (ν₀).real b.goodᶜ ≤ Real.exp (-256*T))
    (hcost : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-T) ≤ A^(-63:ℝ)*H)
    (ho : (b.grid.cells ⟨i,hi⟩:ℝ) ≤ Real.exp (2*A)) (hlarge : 4*A^260 ≤ Real.exp A)
    (he : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-127*T) ≤ Real.exp (-31*A)*H)
    (hm : let r := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
          ∀ p : Atom, (ℓ₀)*r < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*r →
            Capped ((ν₀).restrict (h.safe ((level) i))) 2
              (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p) (A^(-80:ℝ)*H))
    (hf : let r := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
          ∀ p : Atom, A^2*r < dist p.1 p.2 →
            Capped ((ν₀).restrict (h.safe ((level) i))) 2
              (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p) (Real.exp (-31*A)*H))
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) :
    Bound ν₀ 2 (fun z => b.spinSignal i X (tile t j) z -
      (b.turnView hi hl hu).raw t (b.spinDirection i X z) j) (A^(-61:ℝ)*H) := by
  let L := b.gapBelt hi hl hu t j
  have ha := s.pos
  have hβ := q.beta
  have hK := Shot.readingCost_pos (ℓ₀)
  have hY : 0 ≤ Y := (mul_nonneg (kineticCost_nn s) (norm_nonneg _)).trans hy.kinetic
  have hdir := b.spin_direction_zero hi.le X hb L
  have hz := h.safe_meas (s.flat_shot b.grid i).bound
  have hw := (measureReal_mono (Set.compl_subset_compl.mpr (b.safe i))).trans hp
  have hc' : 6*(Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-127*T) ≤ Real.exp (-31*A)*H := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) he
    linarith only [mul_nonneg (mul_nonneg hK (show 0 ≤ 4/β^2 by positivity)) hY]
  have ht := gap_centered_fee hdir.1 hdir.2
    (b.gap_tail hi hb hy L (b.gapBelt_size hi hl hu t j)) hz hw hc'
    (b.gap_band_read hi hl hu t j hh hm hf)
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hv := b.turn_weight hi
  have hb' : Bound ν₀ 2 (fun z =>
      (b.turnView hi hl hu).cellMean (ℓ₀) t (b.spinDirection i X z) j -
      (b.turnView hi hl hu).raw t (b.spinDirection i X z) j) (A^(-62:ℝ)*H) := by
    have hg := ht.scale (-((b.turnWeight hi)⁻¹))
    rw [norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hv.1.le)] at hg
    have hg' := hg.mono ((mul_le_mul_of_nonneg_right hv.2 ht.pos).trans
      (gap_band_price (N:=A) (by linarith) le_rfl (by linarith) hlarge hh ho (one_div _) (one_div_pos.mpr hn)))
    convert hg' using 1
    funext z
    simp only [L,gapBelt, ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply,b.spin_change_eq hi hl hu,sub_add_cancel,View.rawForm_apply,
      neg_mul,inv_mul_cancel_left₀ hv.1.ne',neg_sub]
  have hr' := b.gap_rounding hi hl hu hA hh hD hr hℓ hℓ' hs hc hre hμ hb hy hp hcost t j
  have he' : A^(-62:ℝ)*H + A^(-62:ℝ)*H ≤ A^(-61:ℝ)*H := by
    rw [←add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hh
    rw [show (-61:ℝ) = -62 + 1 by norm_num,Real.rpow_add ha,Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left hA (Real.rpow_pos_of_pos ha (-62)).le, Real.rpow_pos_of_pos ha (-62)]
  simpa only [spinSignal,b.spin_change_eq hi hl hu,sub_sub_sub_cancel_left] using
    (hb'.sub hr' (by decide)).mono he'

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
