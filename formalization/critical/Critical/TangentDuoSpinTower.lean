import Critical.TangentDuoSpinGate
import Critical.TangentDuoSpinStable
import Critical.TangentDuoCrude
import Critical.AnnulusPointPrice
import Critical.AnnulusFreeZone

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance duoOuterRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance duoOuterRawVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)


variable [NeZero n]

theorem spin_raw_le (h : (1/(n:ℝ))^2 ≤ v.old) (x : UnitTorus) (i : Cell n) :
    ‖v.rawForm x i‖ ≤ Reading.report_bound.choose * (n:ℝ)^6 := by
  let C := Reading.report_bound.choose
  have hc : 0 ≤ C := Reading.report_bound.choose_spec.1
  have ht := v.active
  have hu : v.old ≤ 1 := by linarith only [v.spans,v.small]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  show ‖v.rawForm x i‖ ≤ C * (n:ℝ)^6
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro T
  have h₀ (p : α × α) : ‖(v.kernel T p).re‖ ≤ C/v.old^2 * ‖T‖ := by
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hb : ‖(((v.old^3:ℝ):ℂ)*v.kernel T p)‖ ≤ C*v.old*‖T‖ :=
      Reading.report_bound.choose_spec.2 ht hu T p
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hb
    apply le_of_mul_le_mul_left _ (show 0 < v.old^3 by positivity)
    refine hb.trans_eq ?_
    field_simp
    ring
  rw [rawForm_apply,raw_stripe,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ((1/(n:ℝ))^2)⁻¹)]
  have he := norm_setIntegral_le_of_norm_le_const
    (μ:=π₀) (f:=fun p => (v.kernel T p).re)
    (measure_lt_top _ (stripe (1/(n:ℝ)) (tile x i))) (fun p _ => h₀ p)
  have he' := he.trans (mul_le_of_le_one_right (by positivity) ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one))
  have h₁ := div_le_div_of_nonneg_left hc (by positivity : 0 < ((1/(n:ℝ))^2)^2)
    (pow_le_pow_left₀ (by positivity) h 2)
  have h₂ := he'.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ((1/(n:ℝ))^2)⁻¹)).trans_eq ?_
  field_simp
  ring

end Critical.Tangent.FreeSum.View
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinTowerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinTowerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinTowerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i


def SpinTowerBudget (h : s.Room w) : Prop :=
  ∀ k ≤ s.grid.k, (Room.motionBudget s:ℝ)*‖h.combined (coord (s.grid.firstFace (-β*A)+1)) k‖ ≤
    (β/2)^2 * Shot.speed m A

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_tower_budget (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)), SpinTowerBudget h := by
  filter_upwards [Room.coord_small (W:=W) (B:=B) φ m,
    eventually_ge_atTop (4*φ.radius)] with A hc hφ
  intro s x h
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  exact hc h heps _

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_uniform_turn (hr : SpinTowerBudget h) (i : ℕ) (z : ℕ → Ω) :
    ‖b.turnTest i z‖ ≤ Shot.speed m A := by
  let a := b.front i
  let p := s.flat_shot b.grid i
  have ha := a.positive
  have hb := a.pos
  have hs : a.S ≤ 1 := by
    have hh := (b.grid.interval i).2
    have hβ := q.beta
    have hu : b.grid.atTime i ≤ 0 := hh.trans (by nlinarith only [hβ,s.pos])
    change (b.front i).S ≤ 1
    rw [b.front_time]
    exact Real.exp_le_one_iff.mpr (by linarith only [hu])
  have h₁ : ‖h.jointRate (π₁) ((level) i) z‖ ≤ (β/2)^2 * Shot.speed m A :=
    (h.jointRate_bound (π₁) p.bound z).trans (hr _ p.bound)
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_absolute (hr : SpinTowerBudget h) (hi : i < endIndex)
    (t : UnitTorus) (j : Cell (b.grid.cells ⟨i,hi⟩)) (z : ℕ → Ω) :
    ‖b.spinRate hi t j z‖ ≤ Shot.readingCost (D₀*Real.log A) * Shot.speed m A := by
  let n := b.grid.cells ⟨i,hi⟩
  let a := 1/(n:ℝ)
  let r := b.grid.scale i
  let p := s.flat_shot b.grid i
  letI := b.turn_pos hi
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos _
  have hr' : 0 < r := Real.exp_pos _
  have ha : 0 < a := one_div_pos.mpr hn
  have har : a ≤ r := (div_le_iff₀' hn).mpr (b.turn_spacing hi).1
  have hs : (b.front i).S ≤ 1 := by
    rw [b.front_time]
    have hu := (b.grid.interval i).2
    exact Real.exp_le_one_iff.mpr (by nlinarith only [q.beta,s.pos,hu])
  have he := Shot.readingCost_pos (D₀*Real.log A)
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg he (show 0 ≤ Shot.speed m A from (Real.exp_pos _).le)) ?_
  intro u
  let T := b.turnTest i z u
  change ‖(a/r)^6 * p.cubeIntegral h a (D₀*Real.log A) T (tile t j)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (a/r)^6)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
    ((div_le_one hr').mpr har))).trans ?_
  refine (Shot.cube_cost p h hs ha (D₀*Real.log A) T (tile t j)).trans ?_
  rw [mul_assoc (Shot.readingCost _) (Shot.speed _ _)]
  exact mul_le_mul (mul_le_of_le_one_right he hs)
    ((b.turnTest i z).le_of_opNorm_le (b.spin_uniform_turn hr i z) _) (norm_nonneg _) he

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
