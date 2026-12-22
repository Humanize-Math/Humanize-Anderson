import Critical.TangentDuoSpinInitial
import Critical.SpatialRestartRelayEarly
import Critical.SpatialRestartOrbitTerminalPressure
import Critical.TangentSlotNearEarlyMix


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeTerminalEarlyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance freeTerminalEarlySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeTerminalEarlyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


local notation "rad" => b.grid.scale
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)

theorem spin_early_normal (j : ℕ) (X : Column) (z : Z₀) (p : Ends) :
    let a := b.front j
    let T := b.earlierJet j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) j) z
    let v := (forward (r₀) w.2.1.2.1 X).2.1
    Reading.report a.positive (b.spinEarlier j X z) p =
      ((a.S^3:ℝ):ℂ)* -slotOutput a z v T (normalPulse a p.1) (normalPulse a p.2) := by
  intro a T v
  rw [report_normal]
  exact congrArg (fun r : ℂ => ((a.S^3:ℝ):ℂ)*r) (Shot.entry a z v T
    (normalPulse a p.1) (normalPulse a p.2))

theorem spin_axis_dawn (a : PulseInitial q) {o : ℕ}
    (ho : 1 ≤ o) (hH : 0 < H)
    (hj : (level) j < s.grid.k)
    (hh : b.SpinInitial j X H (A^(o-1))) (hc : a.C ≤ A)
    (hs : Alarm.Thermal.Slender (b.grid.atTime j))
    (p : Ends) (hx : M*Real.log A*rad j < dist p.1 p.2)
    (hR : a.C ≤ M*Real.log A)
    (hM : 20000000 ≤ M*Real.log A) (hU : M*Real.log A*rad j ≤ 1) :
    let S := (b.front j).S
    let P₀ := 12*(A^o)^2
    let D := A^o * H/S
    let E := Real.exp (-(a.γ*(M*Real.log A)))
    Capped ((ν₀).restrict (h.safe ((level) j))) 128
      (fun z => Reading.report (b.front j).positive (b.spinEarlier j X z) p)
      ((S^3*earlyCost P₀ E S)*(2*D)) := by
  intro S P₀ D E
  let S₁ := h.safe ((level) j)
  let R := M*Real.log A*rad j
  have hr' : 0 < rad j := Real.exp_pos _
  have hA : 2 ≤ A := by linarith only [s.large]
  have hP₀ : A^(o-1) ≤ A^o := pow_le_pow_right₀ (one_le_two.trans hA) (by omega)
  have h₁ : 2 ≤ M*Real.log A := by linarith only [hM]
  have h₂ : 0 < R := mul_pos (zero_lt_two.trans_le h₁) hr'
  have hS : 0 < S := (b.front j).positive
  have hv : H + ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ (b.front j).S*D := by
    refine le_trans (add_le_add (le_mul_of_one_le_left hH.le
      (one_le_pow₀ (one_le_two.trans hA) (n:=o-1))) hh.2.1) ?_
    change A^(o-1)*H + A^(o-1)*H ≤ S*(A^o * H/S)
    rw [mul_div_cancel₀ _ hS.ne',←two_mul,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA
      (pow_nonneg s.pos.le (o-1))).trans_eq ?_) hH.le
    rw [←pow_succ',Nat.sub_add_cancel ho]
  have hP : 1 ≤ A^o := one_le_pow₀ (by linarith only [s.large])
  have hP' : 1 ≤ P₀ := by unfold P₀; linarith only [one_le_pow₀ (n:=2) hP]
  have hm' : M*Real.log A = R/Real.exp (b.grid.atTime j) := by
    exact (mul_div_cancel_right₀ _ hr'.ne').symm
  let v := s.flat_shot b.grid j
  obtain ⟨hl,_⟩ := a.leg h v.bound v.arc hs h₂ hP
    (hc.trans (le_self_pow₀ (by linarith only [s.large]) (Nat.ne_of_gt ho)))
    (hR.trans_eq hm') (fun z => (hh.1 z).trans (div_le_div_of_nonneg_right hP₀ hS.le))
  have he : initialError a.γ R (b.grid.atTime j) = E := by unfold initialError;rw [←hm']
  have he₀ : 0 ≤ E := (Real.exp_pos _).le
  have he₁ : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg a.pos.le (zero_le_two.trans h₁)))
  have hleg (z : Z₀) (y : UnitTorus) :
      EarlyLeg (b.front j) z (normalPulse (b.front j) y) y (initialRadius R) P₀ E := by
    rw [←he]
    exact hl z y
  have hc' : Capped ((ν₀).restrict S₁) 128 (b.earlierJet j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) j)) D := by
    have hc₀ := hh.2.2.short Set.univ (K:=0) (by
      rw [mul_zero,Real.exp_zero,Measure.real_def,Measure.restrict_apply_univ]
      exact measureReal_le_one)
    rw [Measure.restrict_univ,neg_zero,Real.exp_zero,mul_one] at hc₀
    exact hc₀.mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hP₀ hH.le) hS.le)
  have hend : Real.sqrt (s.grid.t (((level) j)+1)) ≤ 2*rad j := (terminal_after hj v.arc).2
  have hr₀ : 0 < initialRadius R := by unfold initialRadius; positivity
  have hr₁ : 9*(256*initialRadius R) ≤ 1 := by unfold initialRadius R;linarith only [hU]
  have hw : rad j ≤ initialRadius R := by
    unfold initialRadius R
    linarith only [mul_le_mul_of_nonneg_right hM hr'.le]
  have hs₀ : (b.front j).S ≤ (initialRadius R)^2 := by
    rw [b.front_radius]
    exact pow_le_pow_left₀ hr'.le hw 2
  refine early_single hc' (mul_nonneg (pow_nonneg hS.le _) (earlyCost_nn _ _ _)) ?_
  filter_upwards [ae_restrict_mem (h.safe_meas v.bound),
    ae_restrict_of_ae (b.terminal_reach j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) hj)] with z hz ht'
  rw [b.spin_early_normal j X z p,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg (b.front j).positive.le _),norm_neg,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((early_far _ _ hH hr₀ hr₁ hs₀ hP' he₀ he₁
    (hleg z _) (hleg z _) ?_ ?_).trans (early_fee hS hP' he₀ he₁ hv (norm_nonneg _)))
    (pow_nonneg hS.le _)
  · unfold initialRadius
    change R < dist _ _ at hx
    linarith only [h₂,hx]
  intro u u' hu hu'
  rw [←inner_conj_symm]
  have hm : ⟪b.earlierJet j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) j) z (u':H₀),(u:H₀)⟫_ℂ = 0 := by
    apply ht' hz hu' hu
    rw [dist_comm]
    unfold initialRadius
    change R < dist _ _ at hx
    linarith only [hend,hw,show 20000000*rad j ≤ R from
      mul_le_mul_of_nonneg_right hM hr'.le,hx,h₂]
  rw [hm,map_zero]


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
