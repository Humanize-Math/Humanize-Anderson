import Critical.TangentDuoSpinClips
import Critical.TangentDuoSpinTariff
import Critical.AnnulusFreePointRoom

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinSettlementInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinSettlementSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinSettlementBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even



theorem spin_bill (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) (t : UnitTorus)
    (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) (Y : (ℕ → Ω) → ℝ)
    (hmv : MovingProbes m)
    (hD : Bound ν₀ 128 (fun z => b.spinChange hi (tile t j) (b.spinDirection i X z))
      (3*(A^(-1/7:ℝ)*H)))
    (hY : Bound ν₀ 128 (fun z => b.spinSignal i X (tile t j) z - Y z)
      (3*(A^(-1/7:ℝ)*H)))
    (hY' : Measurable Y) (hn : 64 ≤ A) (hh : 0 ≤ H) (ht : θ ≤ 1/100000000)
    (hQ : 4096 ≤ FreeSum.allowance A θ)
    (he : (b.turnView hi hl hu).envelope ≤ 8*A^(1/1000:ℝ))
    (hm : Measurable (fun z => (b.turnView hi hl hu).cellMean (ℓ₀) t (b.spinRead i X z) j)) :
    let v := b.turnView hi hl hu
    Bill ((ν₀).restrict (h.safe ((level) (i+1)))) (fun z =>
      v.cellMean (ℓ₀) t (b.spinRead i X z) j - Y z)
      (((Board.reserve A H/2)/(2+4*v.envelope))/8) := by
  intro v
  let μ := (ν₀).restrict (h.safe ((level) (i+1)))
  have ht' := point_receiver hn hh ht hQ v.envelope_nn he
  have hb : Bound μ 128 (fun z => v.cellMean (ℓ₀) t (b.spinRead i X z) j - Y z)
      ((Board.reserve A H/2)/(2+4*v.envelope)/8) := by
    refine (((hD.add hY (by decide)).mono_measure Measure.restrict_le_self).major
      (hm.sub hY').aestronglyMeasurable ?_).mono (by linarith only [ht'])
    filter_upwards [b.spin_read_on hmv i X] with z hz
    rw [hz,b.spin_change_eq hi hl hu,spinSignal,sub_add_sub_cancel]
  exact ⟨hb.pos,hm.sub hY',by simpa only [Nat.cast_ofNat] using hb.upper⟩

theorem spin_receipt (hi : i < endIndex) (hmv : MovingProbes m)
    (hn : 64 ≤ A) (hH : 0 ≤ H) (ht : θ ≤ 1/100000000)
    (hp : FreeSum.Price A θ (c₁)) (hq : Shortage A θ D₀)
    (hQ : 4096 ≤ FreeSum.allowance A θ) (hf : (4/β)^4 ≤ A)
    (hd : 0 ≤ D₀) (hD : (load₀).D i X ≤ H)
    (hb : SpinBudget (h:=h))
    (hs : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H
      (2*historyExponent m+60))
    (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hh : b.SpinSharp i X (Real.exp ((historyExponent m+52)*A)*H))
    (he : (ν₀).real b.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hclip : b.RareClips X i)
    (hsaved : ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ j, b.spinSaved hi X t j (A^(-1/7:ℝ)*H)) :
    b.SpinReceipt hi X H := by
  intro hl hu'
  letI := b.turn_pos hi
  let v := b.turnView hi hl hu'
  have he' := v.envelope_small hn ht hp (b.spin_span hi hl hu')
  have hw := spin_small_cell hq ht
  have hℓ := mul_nonneg hd (zero_le_one.trans hq.scale)
  obtain ⟨hu₁,hu₂⟩ := spin_small_scale (r:=b.grid.scale i) hn q.beta hf (Real.exp_pos _)
    (Real.exp_le_exp.mpr (b.grid.interval i).2) hw hℓ hH hD
  have hcost := spin_small_tail hn hw hH hr (historyExponent m)
  have hc' := (measureReal_mono (Set.compl_subset_compl.mpr (b.safe i))).trans he
  have hs₁ := b.spin_center_price i hn hs hH hc hr hu
  have hs₂ := b.spin_reading i hn hs hH hc hr hu
  have hr' : 0 ≤ A^(-1/7:ℝ)*H := by have hp := s.pos; positivity
  filter_upwards [hsaved] with t hs'
  let G := b.spinUncut hi X t
  have hpaid (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) :=
    b.spin_clips hi t j hb hq ht hQ hH (hs₂ (tile t j)) hh he
      (hcost.trans (half_le_self hr')) (hs' j) (hclip (tile t j))
  have hG (j) : Measurable[b.spinLocal hi t j] (G j) := stronglyMeasurable_condExp.measurable
  have hG' (j) : Measurable (G j) := (hG j).mono (b.spin_local_le hi t j) le_rfl
  refine ⟨G,⟨(hpaid 0).1.pos,⟨hG',?_,?_,?_⟩,?_⟩,?_,?_⟩
  · intro j
    exact (integral_condExp (b.spin_local_le hi t j)).trans
      (b.spin_direction_zero hi.le X hb (b.spinForm i (tile t j))).2
  · intro j
    simpa only [Nat.cast_ofNat] using (hpaid j).1.mem
  · intro j
    simpa only [cost,Nat.cast_ofNat] using ENNReal.toReal_le_of_le_ofReal
      (hpaid j).1.pos (hpaid j).1.upper
  · intro j
    refine (hG j).mono (b.spin_local_inside hi t j ?_) le_rfl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlog := hq.scale
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self D₀)
      (zero_le_one.trans hlog),mul_nonneg (abs_nonneg D₀) (zero_le_one.trans hlog),hlog]
  · intro j
    simpa only [Nat.cast_ofNat] using (hpaid j).2.2.upper
  · intro j hme
    refine b.spin_bill hi hl hu' t j (G j) hmv ?_ (hpaid j).2.1 (hG' j) hn hH ht hQ he' hme
    exact (b.spin_change_bound hi hl hu' hs₁ hℓ hu₁ hb hh hc' hcost t j).mono
      (by linarith only [hu₂])

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
