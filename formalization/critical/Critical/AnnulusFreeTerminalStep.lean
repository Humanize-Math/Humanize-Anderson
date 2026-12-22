import Critical.AnnulusFreeTerminalMotion
import Critical.TangentDuoSpinBeams
import Critical.TransitArcGreenWeight
import Critical.TransitArcGreenOutsideFee


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeTerminalStepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
local instance freeTerminalStepSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeTerminalStepBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


theorem spin_remote_step (hi : i < endIndex)
    (hb : SpinBudget (h:=h)) (hq : Shortage A θ D₀)
    (hn : 64 ≤ A) (hl : 400 ≤ Real.log A) (hM : 1 ≤ D₀) (hMA : D₀ ≤ A)
    (hθ : 0 ≤ θ) (hg : 0 < g) (hx : 1 ≤ g*A)
    (hc : Clearance A θ (c₁) (b.grid.cells ⟨i,hi⟩) (L₁))
    (hk : FreeSum.colours (FreeSum.depth A (c₁))^2 ≤ Q₀)
    (hd₀ : g/4 ≤ |b.spinDen i|) (h₁ : Reading.report_bound.choose ≤ A)
    (ha : annularGain A 128 ≤ Real.exp (13*A)) (hnorm : normal256 ≤ A) (hstop : Turn.stop ≤ A)
    (hh : 0 ≤ H) (hD : (load₀).D i X ≤ H)
    (hf : forward (r₀) w.2.1.2.1 X ≠ 0 → Shot.factor A (r₀) w.2.1.2.1 X ≤ H)
    (hs : letI := b.turn_pos hi; ∀ t, b.SpinSupply hi X H t) (hpat : b.SpinPatterns i g) :
    b.SpinRemoteStep hi X H := by
  letI := b.turn_pos hi
  have hp := zero_lt_one.trans_le hq.large
  have hc₀ : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hr : 0 < 1/(b.grid.cells ⟨i,hi⟩:ℝ) := by positivity
  have hv : (((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ))) ≤ (FreeSum.depth A (c₁):ℝ)/((b.grid.cells ⟨i,hi⟩):ℝ) :=
    (le_mul_of_one_le_left hc.width.le (show (1:ℝ) ≤ 2 by norm_num)).trans hc.distance
  have hl₀ : 1 ≤ Q₀ := le_trans (by norm_num : (1:ℝ) ≤ 4096) hc.large
  have hres : 0 ≤ Board.reserve A H := by unfold Board.reserve; positivity
  have hres' : Board.reserve A H ≤ H := by
    have hu' : A^(1/5000:ℝ)*A^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hp]
      exact Real.rpow_le_one_of_one_le_of_nonpos hq.large (by norm_num)
    unfold Board.reserve
    linarith only [mul_le_mul_of_nonneg_right hu' hh,hh]
  have hR : 0 ≤ (load₀).D i X + Board.reserve A H/2 := by
    exact add_nonneg ENNReal.toReal_nonneg (by positivity)
  have hR' : (load₀).D i X + Board.reserve A H/2 ≤ 2*H := by
    linarith only [hres',hD,hh]
  have hlog : 1 ≤ Real.log A := by linarith only [hl]
  intro hl' hu
  let v := b.turnView hi hl' hu
  filter_upwards [hpat hi hl' hu] with t ht
  obtain ⟨κ,Y,hκ,hdec,hw,hY,hY',hY₀,S,hS,hδ,hpatt⟩ := ht
  have hy := b.spin_total_remote hi t hn hl hh ha hf hg hx hd₀ hnorm hstop
  have hm : StronglyMeasurable (fun z => b.turnTest i z (b.spinTotal hi X t z)) :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      ((b.turnTest_meas i).prodMk (b.spinTotal_meas hi t (hs t)))
  intro p hdist
  obtain ⟨k,hp₀⟩ := View.closure_tile (b.grid.cells ⟨i,hi⟩) t p.1
  have hbound := green_weight (b.ready.cells ⟨i,hi⟩) (b.spinDen i) k (fun j => (test_one (last)
    (FreeSum.tile t j) (inv_pos.mpr (show (0:ℝ) < b.grid.cells ⟨i,hi⟩ by exact_mod_cast NeZero.pos _))).le)
    hc.width.le (b.beams_basis hi t hlog) (b.beams_primitive hi X t hlog)
    hκ hq.large hg hdec hY hY' hM hw p hp₀ (Real.exp_pos _) le_rfl hpatt hS hδ (Real.exp_pos _).le
    (b.turn_maximum hi hl' hu h₁ (hb _ (s.flat_shot b.grid i).bound) p)
    ((aperture_card hv).trans hk) hl₀ (b.beams_budget hi t hlog (hs t) hq hc hg hR hd₀)
    _ hy ((v.greenForm p).continuous.comp_stronglyMeasurable hm).measurable rfl
  have hf' := hbound.mono (outside_fee hn le_rfl hMA hκ hw hr hdist hθ hg hY₀ hR hR' (historyExponent m))
  rw [div_eq_inv_mul _ ((1/(b.grid.cells ⟨i,hi⟩:ℝ))^6)]
  refine (hf'.capped.mono_measure Measure.restrict_le_self).weighted (by positivity) ?_
  apply Eventually.of_forall
  intro z
  rw [View.greenForm_apply,norm_mul,Real.norm_of_nonneg (pow_nonneg hr.le 6),
    inv_mul_cancel_left₀ (pow_pos hr 6).ne']

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
