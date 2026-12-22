import Critical.TangentDuoSpinUntilt
import Critical.TangentDuoSpinSettlement
import Critical.AnnulusFreePointRoom

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance spinPointMixedCellSampleReportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spinPointMixedCellSampleReportVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)


variable [NeZero n]


local notation "t₀" => 1/(n:ℝ)
local notation "E₀" => α × α


theorem spin_point_report (h : (t₀)^2 ≤ v.old) (ℓ : ℝ)
    (x : UnitTorus) (i : Cell n) (p : E₀) (T : K) :
    ‖v.pointForm ℓ x i p T‖ ≤ testCost ℓ *
      ‖Reading.report v.active T (baseAt x i p)‖ := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have ht := v.active
  rw [Real.norm_eq_abs]
  refine v.pointForm_le ℓ x i p T (norm_nonneg _) ((Complex.abs_re_le_norm _).trans ?_)
  change ‖v.kernel T (baseAt x i p)‖ ≤ ‖(((v.old^3:ℝ):ℂ)*v.kernel T (baseAt x i p))‖/(t₀)^6
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [le_div_iff₀ (by positivity : 0 < (t₀)^6),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h 3) (norm_nonneg _)

theorem spin_point_size (h : (t₀)^2 ≤ v.old) (ℓ : ℝ)
    (x : UnitTorus) (i : Cell n) (p : E₀) (T : K) :
    ‖v.pointForm ℓ x i p T‖ ≤
      Reading.report_bound.choose * testCost ℓ * v.old * ‖T‖ := by
  have hu : v.old ≤ 1 := by linarith only [v.spans,v.small]
  exact (v.spin_point_report h ℓ x i p T).trans ((mul_le_mul_of_nonneg_left
    (Reading.report_bound.choose_spec.2 v.active hu T _) (testCost_nn ℓ)).trans_eq (by ring))

end Critical.Tangent.FreeSum.View
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinPricingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinPricingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinPricingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i


local notation "S₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "M₀" => Real.exp ((historyExponent m+18)*A)

variable {j : ℕ} {Y : ℝ}

local notation "ℓ₀" => D₀*Real.log A
theorem spin_pricing (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    (v : View (b.grid.cells ⟨j,hj⟩) A θ)
    (hold : v.old = (b.front j).S)
    (hmv : MovingProbes m)
    (hn : 64 ≤ A) (hh : 0 ≤ H) (hM : 1 ≤ D₀)
    (ht : θ ≤ 1/100000000) (hq : Shortage A θ D₀) (hQ : 4096 ≤ FreeSum.allowance A θ)
    (hb : SpinBudget (h:=h))
    (hhi : b.SpinSharp j X (Real.exp ((historyExponent m+52)*A)*H))
    (h₁ : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (he : (ν₀).real b.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hs : b.SpinNear hj X H)
    (hu : v.envelope ≤ 8*A^(1/1000:ℝ)) (t : UnitTorus) :
    Fields (OffBall.regions W) t ((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ))
      (FreeSum.allowance A θ*((load₀).D j X + Board.reserve A H/2)/8)
      (h.safe ((level) (j+1))) v (ℓ₀)
      ((Board.reserve A H/2)/(2+4*v.envelope)) (b.spinRead j X) := by
  intro p hp'
  have ha := (b.spin_round hj).1
  have hold' : (1/((b.grid.cells ⟨j,hj⟩):ℝ))^2 ≤ v.old := by
    rw [hold,b.front_time,two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (by positivity) ha _
  have hcost := spin_small_tail hn (spin_small_cell hq ht) hh h₁ (historyExponent m)
  have hr' : 0 ≤ A^(-1/7:ℝ)*H := by have hp := s.pos; positivity
  let L (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) := v.pointForm (ℓ₀) t i p
  let F (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) := fun z => L i (b.spinDirection j X z)
  let G (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) := (ν₀)[F i | b.spinLocal hj t i]
  let δ := A^(-1/7:ℝ)*H
  let D := (load₀).D j X
  have hb₁ : 0 ≤ δ := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hq.large) _) hh
  have hc : 0 ≤ cellPrice A D₀ := by unfold cellPrice; positivity
  have hd : 0 ≤ D := ENNReal.toReal_nonneg
  have hB := point_room hq hQ hd hh
  have hG (i) : Measurable[b.spinLocal hj t i] (G i) := stronglyMeasurable_condExp.measurable
  have hG' (i) : Measurable (G i) := (hG i).mono (b.spin_local_le hj t i) le_rfl
  have hi (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) : Bound ν₀ 128 (G i) (2*(cellPrice A D₀*D+δ)) ∧
      Bound ν₀ 128 (fun z => F i z - G i z) (3*δ) := by
    have hpt := View.point_near (n:=b.grid.cells ⟨j,hj⟩)
      (by exact_mod_cast NeZero.pos (b.grid.cells ⟨j,hj⟩)) (one_le_mul_of_one_le_of_one_le hM hq.scale)
      t i p hp'
    have hdist := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (mul_nonneg (zero_le_one.trans hM) (zero_le_one.trans hq.scale))) (by norm_num : (0:ℝ) ≤ 3/2)
    refine b.spin_point_charge hj t i (View.baseAt t i p) (L i) ?_ ?_ ht hq hh hs
      (hpt.1.trans hdist) (hpt.2.trans hdist) hb hhi he (hcost.trans (half_le_self hr'))
    · simpa only [hold] using v.spin_point_report hold' (ℓ₀) t i p
    · simpa only [hold] using v.spin_point_size hold' (ℓ₀) t i p
  refine ⟨G,⟨(by positivity : 0 ≤ 2*(cellPrice A D₀*D+δ)).trans hB,
    ⟨hG',?_,?_,?_⟩,?_⟩,?_⟩
  · intro i
    exact (integral_condExp (b.spin_local_le hj t i)).trans
      (b.spin_direction_zero hj.le X hb (L i)).2
  · intro i
    simpa only [Nat.cast_ofNat] using (hi i).1.mem
  · intro i
    refine le_trans ?_ hB
    simpa only [cost,Nat.cast_ofNat] using ENNReal.toReal_le_of_le_ofReal (hi i).1.pos (hi i).1.upper
  · intro i
    refine (hG i).mono (b.spin_local_inside hj t i ?_) le_rfl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlog := zero_le_one.trans hq.scale
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hM,le_abs_self D₀]) hlog
  · intro i
    have hb' := (hi i).2.mono_measure (Measure.restrict_le_self (s:=h.safe ((level) (j+1))))
    have he' := hb'.upper
    simp only [Nat.cast_ofNat] at he'
    refine Bill.mono ?_ (point_receiver hn hh ht hQ v.envelope_nn hu)
    refine ⟨hb'.pos,((L i).continuous.measurable.comp (b.spinRead_strong j X).measurable).sub
      (hG' i),le_trans ?_ he'⟩
    exact le_of_eq (eLpNorm_congr_ae (by
      filter_upwards [b.spin_read_on hmv j X] with z hz
      simp only [F,L,hz]))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
