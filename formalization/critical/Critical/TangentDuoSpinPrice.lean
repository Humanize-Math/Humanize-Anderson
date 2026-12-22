import Critical.TangentDuoSpinSignal
import Critical.TangentDuoCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

private theorem spin_reserve (hn : 64 ≤ A) (hh : 0 ≤ H) :
    Real.exp (-A)*H ≤ Board.reserve A H := by
  have hn' : 1 ≤ A := by linarith
  have hp := zero_lt_one.trans_le hn'
  have hu : A⁻¹ ≤ A^(-1/8:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have he : Real.exp A ≥ 8*A := by
    have h := Real.add_one_le_exp (A/2)
    have h₁ : 0 ≤ A/2 := by linarith
    have h₂ : (A/2)^2 ≤ (Real.exp (A/2))^2 :=
      pow_le_pow_left₀ h₁ (by linarith only [h]) _
    rw [sq (Real.exp _),←Real.exp_add,add_halves] at h₂
    exact le_trans (by nlinarith only [hn,mul_le_mul_of_nonneg_right hn hp.le]) h₂
  rw [Board.reserve,Real.exp_neg,← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ hh
  calc
    _ ≤ (8*A)⁻¹ := inv_anti₀ (by positivity) he
    _ = A⁻¹/8 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (hu.trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hn' (by norm_num)))) (by norm_num)


theorem spin_reading (i : ℕ) (hn : 64 ≤ A)
    (hs : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) ((Shot.factor A (r₀) w.2.1.2.1 X)) H (2*historyExponent m+60))
    (hH : 0 ≤ H) (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (x : UnitTorus) :
    Even.Bound ((ν₀).restrict (h.safe ((level) i))) 128 (b.terminalReading i X x)
      (cellPrice A D₀ * (2*(load₀).D i X + Board.reserve A H)) := by
  have hp := s.pos
  have h₄ : 4 ≤ A := by linarith only [hn]
  have hD : 0 ≤ (load₀).D i X := ENNReal.toReal_nonneg
  have ha : b.observedDepth i X (s.flat_shot b.grid i) ≤ (load₀).D i X := le_rfl
  refine (b.terminal_cube hs ha hD x).mono ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have he : Real.sqrt ((ν₀).real (h.safe ((level) i))ᶜ) ≤
      Real.exp (-(2*historyExponent m + 80)*A) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hu.trans ?_⟩
    rw [sq,←Real.exp_add,Real.exp_le_exp]
    linarith only [hp,mul_le_mul_of_nonneg_right (crudePrice_history m) hp.le,
      mul_nonneg (historyExponent_nonneg m) hp.le]
  have hk : kineticCost s + 1 ≤ Real.exp ((10+1)*A) :=
    (add_le_add le_rfl (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 10*A))).trans
      (bill_price hc le_rfl)
  have h₃ : 3 ≤ Real.exp A := by linarith only [h₄,Real.add_one_le_exp A]
  have hkr := kineticCost_nn s
  have hR := Reading.report_bound.choose_spec.1
  refine (mul_le_mul he (mul_le_mul hr (mul_le_mul hk
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le) hH)
      (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (spin_reserve hn hH)
  simp only [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hH


theorem spin_unscaled {G : ℝ} (t : UnitTorus)
    (hu : Even.Bound ((ν₀).restrict (h.safe ((level) i))) 128 (b.terminalReading i X t) G) :
    Even.Bound ν₀ 128 ((b.terminalWalk X (i+1) i).read t) (G/((Shot.factor A (r₀) w.2.1.2.1 X))) := by
  have ha := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hz := hu.indicator (h.safe_meas (s.flat_shot b.grid i).bound)
  have hm : Measurable ((b.terminalWalk X (i+1) i).read t) :=
    (b.terminalWalk X (i+1) i).measured.comp (measurable_const.prodMk measurable_id)
  refine (hz.weighted (by positivity : 0 ≤ ((Shot.factor A (r₀) w.2.1.2.1 X))⁻¹) hm.aestronglyMeasurable ?_).mono
    (le_of_eq (inv_mul_eq_div _ _))
  filter_upwards [b.terminal_row_formula X (Nat.lt_succ_self i)] with z hq
  rw [hq t,Real.norm_eq_abs]
  by_cases h' : z ∈ b.good
  · rw [indicator_of_mem h',indicator_of_mem (b.safe i h')]
    refine (Shot.trim_self _ _).trans ?_
    rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),inv_mul_eq_div,Real.norm_eq_abs]
  rw [indicator_of_not_mem h',abs_zero]
  positivity

theorem spin_supply (hi : i < endIndex) [NeZero ((b.grid.cells ⟨i,hi⟩))] (hn : 64 ≤ A)
    (hs : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) ((Shot.factor A (r₀) w.2.1.2.1 X)) H (2*historyExponent m+60))
    (hH : 0 ≤ H) (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hq : Shortage A θ D₀) (hw : normalPrice ≤ Q₀)
    (t : UnitTorus) : b.SpinSupply hi X H t := by
  have ha := s.pos
  have hp : (0:ℝ) < (b.grid.cells ⟨i,hi⟩) := by exact_mod_cast NeZero.pos _
  have hD : 0 ≤ (load₀).D i X := ENNReal.toReal_nonneg
  have h₁ : 0 ≤ Board.reserve A H := by unfold Board.reserve; positivity
  have hR : 0 ≤ ((load₀).D i X + Board.reserve A H/2) := by positivity
  have hK : 0 ≤ Q₀ := (by positivity : 0 ≤ 2*(K₀)^2).trans hq.square
  have hs₀ (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) : FreeSum.Bill ν₀
      (fun z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z)
      (4*cellPrice A D₀ * ((load₀).D i X + Board.reserve A H/2)) := by
    refine (b.spin_extreme hi X t j (b.spin_unscaled _
      (b.spin_reading i hn hs hH hc hr hu _))).mono ?_
    exact le_of_eq (by ring)
  have hs₁ (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) := (hs₀ j).mono (show _ ≤
      (Q₀)*((load₀).D i X + Board.reserve A H/2)/8 by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hq.room_eighth hR)
  have hsys : 16*(D₀*Real.log A)/((b.grid.cells ⟨i,hi⟩):ℝ) ≤ ((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ hp.le
    have hlog := hq.scale
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self D₀)
      (zero_le_one.trans hlog),mul_nonneg (abs_nonneg D₀) (zero_le_one.trans hlog),hlog]
  refine ⟨?_,?_,?_⟩
  · intro j
    refine (b.spin_primitive hi X t j (hs₀ j)).mono ?_
    have hl : 0 ≤ cellPrice A D₀ := by unfold cellPrice; positivity
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,hq.budget]) hR
  · refine ⟨by positivity,⟨fun j => (hs₁ j).meas, b.spin_zero hi X t, ?_, ?_⟩,
      fun j => measurable_const.mul (b.spin_window hi X t j hsys)⟩
    · exact fun j => ⟨(hs₁ j).meas.aestronglyMeasurable,
        (hs₁ j).bound.trans_lt ENNReal.ofReal_lt_top⟩
    intro j
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs₁ j).bound).trans_eq
      (ENNReal.toReal_ofReal (hs₁ j).nn)
  · refine scalar_row W (last) t ?_ hw
    rw [← one_div,div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hp.le
    nlinarith only [hq.scale,abs_nonneg D₀]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
