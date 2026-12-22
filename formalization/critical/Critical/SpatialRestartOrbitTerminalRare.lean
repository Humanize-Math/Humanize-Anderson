import Critical.TangentDuoCrudeLimit
import Critical.TangentDuoSpinPrice
import Critical.TangentDuoPanelIdle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoRareEndInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoRareEndSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoRareEndBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

def clip_test (i : ℕ) (X : Column) (t : UnitTorus) : Prop :=
  ∃ U : Set (ℕ → Ω), MeasurableSet U ∧ (ν₀).real U ≤ A⁻¹ ∧
    ∀ z ∈ b.good, Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X <
      |b.terminalReading i X t z| → z ∈ U

def RareClips (X : Column) (i : ℕ) : Prop := ∀ t, b.clip_test i X t

private theorem quiet_signal (i : ℕ) (X : Column) (t : UnitTorus)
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

theorem clip_moment (i : ℕ) (X : Column) (t : UnitTorus)
    {B : ℝ} (hb : Bound ((ν₀).restrict (h.safe ((level) i))) 128 (b.terminalReading i X t) B)
    (hB : A*B ≤ Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X) :
    b.clip_test i X t := by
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
    rw [← div_eq_mul_inv,le_div_iff₀' s.pos]
    exact hB
  intro z hz hu
  refine subset_toMeasurable _ _ ?_
  change r ≤ ‖S.indicator _ z‖
  rw [Set.indicator_of_mem (show z ∈ S from b.safe i hz),Real.norm_eq_abs]
  exact hu.le

theorem rare_clips {σ : ℝ}
    (i : ℕ) (hn : 64 ≤ A) (hlarge : 4*A^3 ≤ Real.exp A)
    (_hσ : 0 ≤ σ) (hh : H ≤ A*σ) (hw : cellPrice A D₀ ≤ A)
    (hs : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H (2*historyExponent m+60))
    (hH : 0 ≤ H) (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hD : (load₀).D i X ≤ H)
    (hv : forward (r₀) w.2.1.2.1 X = 0 ∨ σ ≤ readingLimit A*‖forward (r₀) w.2.1.2.1 X‖) :
    b.RareClips X i := by
  intro t
  by_cases hx : forward (r₀) w.2.1.2.1 X = 0
  · have hh := b.quiet_signal i X t hx
    refine b.clip_moment i X t ?_ (show A*0 ≤ _ by
      rw [mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (Shot.factor_pos _ _ _ _).le)
    refine (Bound.zero (H:=ℝ)).major ((b.spin_reading i hn hs hH hc hr hu t).measured) ?_
    filter_upwards [ae_restrict_of_ae hh] with z hz
    simp only [hz,Pi.zero_apply,le_rfl]
  refine b.clip_moment i X t (b.spin_reading i hn hs hH hc hr hu t) ?_
  have hl : 1 ≤ A := by linarith only [hn]
  have ha := s.pos
  have hc' : 0 ≤ cellPrice A D₀ := by unfold cellPrice;positivity
  have hr' : Board.reserve A H ≤ H := by
    unfold Board.reserve
    rw [←Real.rpow_add ha]
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num : (1/5000:ℝ)+ -1/8 ≤ 0)
    linarith only [hH,mul_le_mul_of_nonneg_right h₁ hH]
  calc
    _ ≤ A*(cellPrice A D₀*(4*H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hD,hH,hr']) hc') ha.le
    _ ≤ A*(A*(4*(A*σ))) := by gcongr
    _ = 4*A^3*σ := by ring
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

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
