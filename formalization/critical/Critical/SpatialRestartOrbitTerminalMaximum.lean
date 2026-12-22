import Critical.SpatialRestartOrbitTerminalRate
import Critical.TransitArcGreenSensor
import Critical.TangentDuoCrude











noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalMaximumInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

omit [Nonempty Ω] [StandardBorelSpace Ω] in
theorem turnTest_cost (i : ℕ) (z : ℕ → Ω)
    (hr : (Room.motionBudget s:ℝ)*‖h.combined (π₁) ((level) i)‖ ≤ (β/2)^2 * Shot.speed m A) :
    ‖b.turnTest i z‖ ≤ Shot.speed m A := by
  let a := b.front i
  let p := s.flat_shot b.grid i
  have ha := a.positive
  have hb := a.pos
  have hs : a.S ≤ 1 := by
    rw [show a.S = Real.exp (2*b.grid.atTime i) from b.front_time i]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [(b.grid.interval i).2,q.beta,s.pos])
  have h₁ : ‖h.jointRate (π₁) ((level) i) z‖ ≤ (β/2)^2 * Shot.speed m A :=
    (h.jointRate_bound (π₁) p.bound z).trans hr
  have hc : 0 ≤ ‖h.jointRate (π₁) ((level) i) z‖ := ContinuousLinearMap.opNorm_nonneg _

  have h₂ : ‖turnArm a z‖ ≤ (a.base^2)⁻¹ * (a.S/β)^2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro T
    change ‖(((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (T * a.G z))‖ ≤ _
    refine (norm_smul_le (((a.base^2)⁻¹:ℝ):ℂ) (a.G z * (T * a.G z))).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by positivity)
    have h₃ : ‖a.G z‖ ≤ a.S/β := (a.solve z).choose_spec.2
    exact (mul_le_mul h₃ ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h₃ (norm_nonneg T))) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ((turnArm a z).opNorm_comp_le (h.jointRate (π₁) ((level) i) z)).trans
    ((mul_le_mul h₂ h₁ hc (by positivity)).trans ?_)
  rw [←mul_assoc]
  refine mul_le_of_le_one_left (show 0 ≤ Shot.speed m A from (Real.exp_pos _).le) ?_
  have h₄ := pow_le_pow_left₀ ha.le (Reading.base_lower a hs) 2
  have h₅ := a.base_pos
  field_simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg β)]

omit [Nonempty Ω] [StandardBorelSpace Ω] in
private theorem mesh_green {n : ℕ} (v : FreeSum.View n A θ)
    (hv : (1/(n:ℝ))^2 ≤ v.old) (p : Atom) (T : Op) :
    ‖v.greenForm p T‖ ≤ Reading.report_bound.choose * v.old * ‖T‖ := by
  have h₀ : (1/(n:ℝ))^6 ≤ v.old^3 := by
    simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hv 3
  have he : (Reading.report v.active T p).re = v.old^3 * (v.kernel T p).re := by
    rw [Reading.report,Complex.re_ofReal_mul]
    rfl
  have ht := v.active
  rw [FreeSum.View.greenForm_apply,Real.norm_eq_abs]
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans
    (Reading.report_bound.choose_spec.2 v.active (by linarith only [v.spans,v.small]) T p))
  rw [he,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/(n:ℝ))^6),
    abs_of_nonneg (by positivity : 0 ≤ v.old^3)]
  exact mul_le_mul_of_nonneg_right h₀ (abs_nonneg _)

omit [Nonempty Ω] [StandardBorelSpace Ω] in
theorem turn_maximum (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (h₁ : Reading.report_bound.choose ≤ A)
    (hr : (Room.motionBudget s:ℝ)*‖h.combined (π₁) ((level) i)‖ ≤ (β/2)^2 * Shot.speed m A)
    (p : Atom) (z : ℕ → Ω) :
    ‖((b.turnView hi hl hu).greenForm p).comp (b.turnTest i z)‖ ≤
      Real.exp ((historyExponent m+18)*A) := by
  let v := b.turnView hi hl hu
  let n := b.grid.cells ⟨i,hi⟩
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hv : (1/(n:ℝ))^2 ≤ v.old := by
    have hs : 1/(n:ℝ) ≤ b.grid.scale i := (div_le_iff₀' hn).mpr (b.turn_spacing hi).1
    change (1/(n:ℝ))^2 ≤ (b.front i).S
    rw [b.front_time,two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (by positivity) hs 2
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have ha := v.active
  have hm : ‖v.greenForm p‖ ≤ Real.exp A*Real.exp A := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro T
    exact (mesh_green v hv p T).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (h₁.trans he) ((by linarith only [v.spans,v.small] : v.old ≤ 1).trans
        (Real.one_le_exp_iff.mpr s.pos.le)) ha.le (Real.exp_pos A).le) (norm_nonneg _))
  refine ((v.greenForm p).opNorm_comp_le (b.turnTest i z)).trans <|
    (mul_le_mul hm (b.turnTest_cost i z hr) (norm_nonneg (b.turnTest i z)) (by positivity)).trans_eq ?_
  rw [Shot.speed,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
