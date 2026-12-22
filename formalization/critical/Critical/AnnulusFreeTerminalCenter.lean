import Critical.AnnulusFreeTerminalAxis
import Critical.TangentDuoSpinUntilt


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeTerminalCenterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance freeTerminalCenterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeTerminalCenterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even

private theorem spin_axis_fee {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} {Y : α → ℝ} {a D T u b : ℝ}
    (hi : Integrable Y μ) (hc : (∫ z, Y z ∂μ) = 0)
    (hy : Bound μ 256 (fun z => Y z + a) D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : D*Real.exp (-127*T) ≤ u)
    (h : Capped (μ.restrict S) 128 (fun z => Y z + a) b) :
    Capped (μ.restrict S) 128 Y (b+(b+u)) := by
  let Z := fun z => Y z + a
  have hn : Bound μ 2 (Sᶜ.indicator Z) (D * Real.exp (-127*T)) := by
    refine ((hy.shorten (by decide : 2 ≤ 256) (by decide) _).indicator hs.compl).mono ?_
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
      measureReal_nonneg hp (by norm_num : (0:ℝ) ≤ 1/(2:ℕ)-1/(256:ℕ))).trans_eq ?_) hy.pos
    rw [←Real.exp_mul]
    norm_num
    ring_nf
  have hl := (h.bound (hy.measured.mono_measure Measure.restrict_le_self)).indicator hs
  have hu : Bound μ 2 Z (b+u) := by
    have hh := (hl.limit (by decide : 2 ≤ 128)).add (hn.mono hcost) (by decide)
    have he : (fun z => (S.indicator Z) z + (Sᶜ.indicator Z) z) = Z := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    simpa only [he,Z] using hh
  have hm := hu.mean (by decide)
  dsimp only [Z] at hm
  rw [integral_add hi (integrable_const a),hc,zero_add,integral_const,
    measureReal_univ_eq_one,one_smul] at hm
  have ha := ((Bound.constant (μ:=μ) (p:=128) hm).mono_measure
    (Measure.restrict_le_self (s:=S))).capped
  simpa only [add_sub_cancel_right] using h.sub ha (by decide)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem spin_axis_form (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (p : Atom) :
    let v := b.turnView hi hl hu
    ∃ L : Op →L[ℝ] ℝ, (∀ T, L T = (b.front i).S^3*(v.kernel T p).re) ∧
      (∀ T, L T = (Reading.report (b.front i).positive T p).re) ∧
      (∀ T, ‖L T‖ ≤ Shot.readingCost (ℓ₀)*(b.front i).S*‖T‖) := by
  intro v
  let L : Op →L[ℝ] ℝ := ((b.front i).S^3) • Complex.reCLM.comp
    ((v.globalEntry p).restrictScalars ℝ)
  have he (T : Op) : L T = (Reading.report (b.front i).positive T p).re := by
    change (b.front i).S^3 * (v.kernel T p).re =
      (((((b.front i).S^3:ℝ):ℂ)) * v.kernel T p).re
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine ⟨L,fun _ => rfl,he,?_⟩
  intro T
  have hu : (b.front i).S ≤ 1 :=
    h.observation_time (s.flat_shot b.grid i).bound (s.flat_shot b.grid i).arc
  have hi := (b.front i).positive
  have hc := Reading.report_bound.choose_spec.1
  rw [he,Real.norm_eq_abs]
  refine ((Complex.abs_re_le_norm _).trans (Reading.report_bound.choose_spec.2 hi hu T p)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hi.le) (norm_nonneg T)
  exact le_mul_of_one_le_right hc (one_le_pow₀ (by linarith only [abs_nonneg (ℓ₀)]))


theorem spin_remote_root (hi : i < endIndex)
    (hb : SpinBudget (h:=h)) (hn : 64 ≤ A) (hh : 0 ≤ H)
    {Y T : ℝ} (hy : b.SpinSharp i X Y)
    (hp : (ν₀).real b.goodᶜ ≤ Real.exp (-256*T)) (hT : A ≤ T)
    (hcost : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-T) ≤ A^(-63:ℝ)*H)
    (ha : b.SpinAxis hi X H) (hmv : MovingProbes m) :
    b.SpinRemoteRoot hi X H := by
  intro hl hu v r p hfar
  obtain ⟨L,hk,hL,hL'⟩ := b.spin_axis_form hi hl hu p
  let S := h.safe ((level) i)
  have hz : MeasurableSet S := h.safe_meas (s.flat_shot b.grid i).bound
  have hw := (measureReal_mono (Set.compl_subset_compl.mpr (b.safe i))).trans hp
  have hpos := (b.front i).positive
  have hβ := q.beta
  have hK := Shot.readingCost_pos (ℓ₀)
  have hY : 0 ≤ Y := (mul_nonneg (kineticCost_nn s) (norm_nonneg _)).trans hy.kinetic
  have hdir := b.spin_direction_zero hi.le X hb L
  let D := 6*(Shot.readingCost (ℓ₀)*(4/β^2))*Y
  let m₁ := (s.flat_shot b.grid i).expected h (r₀) X
  have hF : Bound ν₀ 256 (fun z => L (b.spinDirection i X z) + L m₁) D := by
    refine (((b.spin_unshifted_tail hy).weighted (mul_nonneg hK hpos.le) ?_).bound
      (hdir.1.aestronglyMeasurable.add aestronglyMeasurable_const)).mono ?_
    · filter_upwards with z
      simp only [Pi.add_apply, ← map_add]
      exact hL' _
    exact le_of_eq (by unfold D;field_simp;ring)
  let u := Real.exp (-31*A)*H
  have hD : D * Real.exp (-127*T) ≤ u := by
    have hh₀ : D * Real.exp (-T) ≤ H := by
      have hh₁ := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn] : 1 ≤ A)
        (by norm_num : (-63:ℝ) ≤ 0)
      refine le_trans ?_ (hcost.trans ((mul_le_mul_of_nonneg_right hh₁ hh).trans_eq (one_mul H)))
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      unfold D
      linarith only [mul_nonneg (mul_nonneg hK (show 0 ≤ 4/β^2 by positivity)) hY]
    rw [show -127*T = -126*T + -T by ring,Real.exp_add,mul_left_comm]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hT,hn])) hh₀
      (mul_nonneg hF.pos (Real.exp_pos _).le) (Real.exp_pos _).le
  let cost := if dist p.1 p.2 ≤ A^2*r then 2*(A^(-15:ℝ)*H) else Real.exp (-31*A)*H
  have hv : Capped ((ν₀).restrict S) 128
      (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p) cost := by
    unfold cost
    split
    · exact ((ha p hfar).1 (by assumption)).1
    exact ((ha p hfar).2 (lt_of_not_ge (by assumption))).1
  have ht := spin_axis_fee hdir.1 hdir.2 hF hz hw hD
    (hv.major (g:=fun z => L (b.spinDirection i X z) + L m₁) (by
      filter_upwards [ae_restrict_mem hz] with z h'
      unfold m₁
      rw [b.spin_direction_on i X z h',map_sub,sub_add_cancel,hL,Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _))
  have hlaw := Measure.restrict_mono (Shot.later_safe h
    (b.terminal_levels (Nat.le_succ i))) (le_refl ν₀)
  have hprice : cost+(cost+u) ≤
      if dist p.1 p.2 ≤ A^2*r then A^(-14:ℝ)*H else Real.exp (-17*A)*H := by
    have hA : 0 < A := by linarith
    unfold u cost
    split
    · have hsmall : Real.exp (-31*A) ≤ A^(-15:ℝ) := by
        rw [Real.rpow_def_of_pos hA,Real.exp_le_exp]
        linarith only [Real.log_le_sub_one_of_pos hA,hA]
      have hnext : A^(-14:ℝ) = A^(-15:ℝ)*A := by
        rw [← Real.rpow_add_one hA.ne']
        norm_num
      rw [hnext]
      have ha := mul_le_mul_of_nonneg_left hn (show 0 ≤ A^(-15:ℝ) by positivity)
      linarith only [mul_le_mul_of_nonneg_right hsmall hh,mul_le_mul_of_nonneg_right ha hh,
        show 0 ≤ A^(-15:ℝ)*H by positivity]
    have hx : 3*Real.exp (-31*A) ≤ Real.exp (-17*A) := by
      exact (mul_le_mul_of_nonneg_right (show 3 ≤ Real.exp (14*A) by
        linarith only [hn,Real.add_one_le_exp (14*A)]) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    linarith only [mul_le_mul_of_nonneg_right hx hh]
  have ht₀ : 0 < (b.grid.cells ⟨i,hi⟩:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hr : 0 < r := by unfold r; positivity
  have he : r^2 ≤ (b.front i).S := by
    have h₀ : r ≤ b.grid.scale i := (div_le_iff₀' ht₀).mpr (b.turn_spacing hi).1
    rw [b.front_time,two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ hr.le h₀ 2
  rw [div_eq_inv_mul]
  refine ((ht.mono hprice).mono_measure hlaw).weighted (by positivity) ?_
  filter_upwards [b.spin_read_on hmv i X] with z hz'
  rw [hz',hk,norm_mul,Real.norm_of_nonneg (pow_nonneg hpos.le 3)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg r) he 3) (norm_nonneg _))
    (by positivity : 0 ≤ (r^6)⁻¹))
  rw [←pow_mul,show (2:ℕ)*3 = 6 by decide,inv_mul_cancel_left₀ (pow_pos hr 6).ne']

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
