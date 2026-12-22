import Critical.TangentDuoCrudeLimit
import Critical.TangentDuoSpinClips
import Critical.AnnulusFreeRareSmall

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance terminalClipInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance terminalClipSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance terminalClipBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even



def strictClip (i : ℕ) (X : Column) (t : UnitTorus) : Prop :=
  ∃ U : Set (ℕ → Ω), MeasurableSet U ∧ (ν₀).real U ≤ (A^256)⁻¹ ∧
    ∀ z ∈ b.good, Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X <
      |b.terminalReading i X t z| → z ∈ U

def StrictClips (X : Column) (i : ℕ) : Prop := ∀ t, b.strictClip i X t

private theorem zero_quiet_signal (i : ℕ) (X : Column) (t : UnitTorus)
    (hv : forward (r₀) w.2.1.2.1 X = 0) : b.terminalReading i X t =ᵐ[ν₀] 0 := by
  let r := s.flat_shot b.grid i
  let U := b.terminalValue i X (b.terminalWalk X i) ((level) i)
  have h₀ : r.blockRow h (r₀) X U =ᵐ[ν₀] 0 := by
    filter_upwards [b.quiet_response hv i ((level) i)] with z hz
    have hzero : Shot.insertion (h.contact r.bound r.arc) z 0 = 0 := by
      ext1 f
      change kineticJet (0:State) (Shot.lift (h.contact r.bound r.arc) z f) = 0
      have hh := kineticJet_bound (0:State) (Shot.lift (h.contact r.bound r.arc) z f)
      have hv₀ : Trajectory.Body.kinetic (0:State) = 0 := rfl
      rw [hv₀,norm_zero,mul_zero,zero_mul] at hh
      exact norm_le_zero_iff.mp hh
    change r.blockRow h (r₀) X (b.terminalValue i X (b.terminalWalk X i) ((level) i)) z = 0
    rw [b.full_row i X r z,hv]
    simp [earlierMark,earlierJet,Room.correctedJet,Shot.sandwich,hzero,hz]
  have hmean : ∫ z, r.blockRow h (r₀) X U z ∂ν₀ = 0 := by
    rw [integral_congr_ae h₀]
    simp
  filter_upwards [h₀] with z he
  change r.cubeIntegral h (b.grid.scale i) (D₀*Real.log A) (r.blockRow h (r₀) X U z -
    ∫ c, r.blockRow h (r₀) X U c ∂ν₀) t = 0
  rw [he,hmean]
  simp [Shot.cubeIntegral,Shot.cubeEntry,physicalHeatSmoothedKernel]

theorem strict_clip_moment (i : ℕ) (X : Column) (t : UnitTorus)
    {B : ℝ} (hb : Bound ((ν₀).restrict (h.safe ((level) i))) 128 (b.terminalReading i X t) B)
    (hB : A^256*B ≤ Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X) :
    b.strictClip i X t := by
  let S := h.safe ((level) i)
  have hS : MeasurableSet S := h.safe_meas (s.flat_shot b.grid i).bound
  let Y := S.indicator (b.terminalReading i X t)
  let r := Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X
  have hr : 0 < r := mul_pos (Real.exp_pos _) (Shot.factor_pos _ _ _ _)
  let U := {z | r ≤ ‖Y z‖}
  have hh : Bound ν₀ 128 Y B := hb.indicator hS
  have hm := hh.norm.mean (by decide)
  have hp := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun z => norm_nonneg (Y z)) (hh.norm.integral (by decide)) r
  refine ⟨toMeasurable (ν₀) U,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    apply le_of_mul_le_mul_left _ hr
    rw [Real.norm_eq_abs] at hm
    refine hp.trans (((le_abs_self _).trans hm).trans ?_)
    rw [← div_eq_mul_inv,le_div_iff₀' (pow_pos s.pos 256)]
    exact hB
  intro z hz hu
  refine subset_toMeasurable _ _ ?_
  change r ≤ ‖S.indicator _ z‖
  rw [Set.indicator_of_mem (show z ∈ S from b.safe i hz),Real.norm_eq_abs]
  exact hu.le

theorem strict_clips {σ : ℝ}
    (i : ℕ) (hn : 64 ≤ A) (hlarge : 4*A^260 ≤ Real.exp A)
    (hσ : 0 ≤ σ) (hh : H ≤ A*σ) (hw : cellPrice A D₀ ≤ A)
    (hs : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H (2*historyExponent m+60))
    (hH : 0 ≤ H) (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hD : (load₀).D i X ≤ H)
    (hv : forward (r₀) w.2.1.2.1 X = 0 ∨ σ ≤ readingLimit A*‖forward (r₀) w.2.1.2.1 X‖) :
    b.StrictClips X i := by
  intro t
  by_cases hx : forward (r₀) w.2.1.2.1 X = 0
  · have hh := b.zero_quiet_signal i X t hx
    refine b.strict_clip_moment i X t ?_ (show A^256*0 ≤ _ by
      rw [mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (Shot.factor_pos _ _ _ _).le)
    refine (Bound.zero (H:=ℝ)).major ((b.spin_reading i hn hs hH hc hr hu t).measured) ?_
    filter_upwards [ae_restrict_of_ae hh] with z hz
    simp only [hz,Pi.zero_apply,le_rfl]
  refine b.strict_clip_moment i X t (b.spin_reading i hn hs hH hc hr hu t) ?_
  have hl : 1 ≤ A := by linarith only [hn]
  have ha := s.pos
  have hc' : 0 ≤ cellPrice A D₀ := by unfold cellPrice;positivity
  have hr' : Board.reserve A H ≤ H := by
    unfold Board.reserve
    rw [←Real.rpow_add ha]
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num : (1/5000:ℝ)+ -1/8 ≤ 0)
    linarith only [hH,mul_le_mul_of_nonneg_right h₁ hH]
  calc
    _ ≤ A^256*(cellPrice A D₀*(4*H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hD,hH,hr']) hc') (pow_nonneg ha.le _)
    _ ≤ A^256*(A*(4*(A*σ))) := by gcongr
    _ = 4*A^258*σ := by ring
    _ ≤ 4*A^260*σ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (by decide)) (by norm_num)) hσ
    _ ≤ Real.exp A*(Real.exp A*‖forward (r₀) w.2.1.2.1 X‖) :=
      readingLimit_clip hl le_rfl (by decide) hlarge (norm_nonneg _) (hv.resolve_left hx)
    _ = Real.exp (10*A)*(‖forward (r₀) w.2.1.2.1 X‖/Real.exp (8*A)) := by
      rw [div_eq_mul_inv,← Real.exp_neg,mul_comm _ (Real.exp (-(8*A))),←mul_assoc,
        ←Real.exp_add,←mul_assoc,←Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      rw [Shot.factor,if_neg hx]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

def spinTight (hi : i < endIndex) (X : Column) (t : UnitTorus)
    (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) (r : ℝ) : Prop :=
  let Z := h.safe ((level) i)
  Capped ((Twin.law (ν₀) (b.spin_local_le hi t j)).restrict (Z ×ˢ Z)) 2
    (fun p => b.spinForm i (tile t j) (b.spinEarlier i X p.1 -
      b.spinEarlier i X p.2)) r

private theorem twice_clipped_price {a V : ℝ}
    (hn : 64 ≤ N) (hh : 0 ≤ H) (hV : 0 ≤ V) (hv : V ≤ H)
    (_ha : 0 ≤ a) (hu : a ≤ N) :
    let B := 2*a*(V+Board.reserve N H/2)
    B*((N^256)⁻¹)^(1/(2:ℝ)-1/128) ≤ N^(-63:ℝ)*H := by
  intro B
  have hN : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hN
  have hr : Board.reserve N H ≤ H := by
    unfold Board.reserve
    rw [←Real.rpow_add hp]
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num : (1/5000:ℝ)+ -1/8 ≤ 0)
    linarith only [hh,mul_le_mul_of_nonneg_right h₁ hh]
  have hb : B ≤ N^(2:ℝ)*H := by
    have hc : 0 ≤ Board.reserve N H := by unfold Board.reserve; positivity
    unfold B
    calc
      _ ≤ 2*N*(H+H/2) := by gcongr
      _ ≤ N^(2:ℝ)*H := by
        rw [Real.rpow_two]
        have h₁ := mul_le_mul_of_nonneg_right hn (mul_nonneg hp.le hh)
        linarith only [h₁,mul_nonneg hp.le hh]
  have hx : ((N^256)⁻¹)^(1/(2:ℝ)-1/128) = N^(-126:ℝ) := by
    rw [←Real.rpow_natCast (x:=N) 256,←Real.rpow_neg hp.le,←Real.rpow_mul hp.le]
    norm_num
  rw [hx]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ N^(-126:ℝ))).trans ?_
  rw [mul_right_comm,←Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) hh

private theorem terminal_tight_cost (hn : 64 ≤ N) (hh : 0 ≤ H) :
    3*(N^(-63:ℝ)*H)+((N^(-63:ℝ)*H+N^(-63:ℝ)*H)+(N^(-63:ℝ)*H+N^(-63:ℝ)*H)) ≤
      N^(-62:ℝ)*H := by
  have hN : 0 < N := by linarith
  rw [show (-62:ℝ) = 1+(-63:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one]
  have hu : 0 ≤ N^(-63:ℝ)*H := by positivity
  linarith only [hu,mul_le_mul_of_nonneg_right hn hu]

theorem spin_short (hi : i < endIndex) (t : UnitTorus)
    (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    (hb : SpinBudget (h:=h)) (hq : Shortage A θ D₀)
    (ht : θ ≤ 1/100000000) (hn : 64 ≤ A)
    (hH : 0 ≤ H)
    (hr : Bound ((ν₀).restrict (h.safe ((level) i))) 128 (b.terminalReading i X (tile t j))
      (cellPrice A D₀ * (2*(load₀).D i X + Board.reserve A H)))
    {Y T : ℝ} (hh : b.SpinSharp i X Y)
    (hp : (ν₀).real b.goodᶜ ≤ Real.exp (-256*T))
    (hcost : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-T) ≤ A^(-63:ℝ)*H)
    (hw : b.spinTight hi X t j (A^(-63:ℝ)*H))
    (hv : b.strictClip i X (tile t j)) (hD₁ : (load₀).D i X ≤ H) :
    Bound ν₀ 2 (fun z => b.spinSignal i X (tile t j) z -
      Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z) (A^(-62:ℝ)*H) := by
  let r := A^(-63:ℝ)*H
  let R := (load₀).D i X + Board.reserve A H/2
  let G := b.spinUncut hi X t j
  have hsmall : cellPrice A D₀ ≤ A := by
    refine le_trans (b:=FreeSum.allowance A θ)
      (by linarith only [hq.cash,show 0 ≤ cellPrice A D₀ by unfold cellPrice; positivity]) ?_
    unfold FreeSum.allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [ht] : θ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos _ _ _ _
  let Y' := b.spinFull i X (tile t j)
  let F := (b.terminalWalk X (i+1) i).read (tile t j)
  have hF : Measurable F :=
    (b.terminalWalk X (i+1) i).measured.comp (measurable_const.prodMk measurable_id)
  have hD₀ : 0 ≤ (load₀).D i X := ENNReal.toReal_nonneg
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
  have h₁ : Bound ν₀ 2 (fun z => b.spinSignal i X (tile t j) z - G z) (3*r) := by
    refine Twin.projection_second (a:=-L (b.spinShift i X))
      (b.spin_local_le hi t j) hd.1 ?_ hS hS' hD' ?_
    · simpa only [Y',spinFull,L,sub_eq_add_neg] using hY
    refine Capped.major hw ?_
    filter_upwards [ae_restrict_mem (hS.prod hS)] with z hz
    unfold spinSignal
    rw [b.spin_direction_on i X z.1 hz.1,
      b.spin_direction_on i X z.2 hz.2,←map_sub,sub_sub_sub_cancel_right]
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
  have htight := twice_clipped_price hn hH hD₀ hD₁
    (show 0 ≤ cellPrice A D₀ by unfold cellPrice; positivity) hsmall
  have h₂ : Bound ν₀ 2 (fun z => G z - c*b.spinValue hi X t j z)
      ((r+r)+(r+r)) :=
    Twin.projected_clipping (b.spin_local_le hi t j)
      (by decide : (2:ℕ) ≠ 0) (b.spin_conditional hi X t j) hd.1 hd.2 hfi
      (d:=L (b.spinShift i X)) (hclip.mono (add_le_add htight le_rfl))
  have hs' := (h₁.add h₂ (by decide)).mono (terminal_tight_cost hn hH)
  simpa only [sub_add_sub_cancel,c] using hs'

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary