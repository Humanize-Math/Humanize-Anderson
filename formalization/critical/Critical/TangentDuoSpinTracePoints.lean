import Critical.TangentDuoSpinTraces
import Critical.AnnulusFreeTwinEntry

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance duoOuterPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance duoOuterPointVolume :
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

local notation "t₀" => 1/(n:ℝ)
local notation "E₀" => α × α
theorem spin_point_norm (h : (t₀)^2 ≤ v.old) (ℓ : ℝ)
    (x : UnitTorus) (i : Cell n) (p : E₀) :
    ‖v.pointForm ℓ x i p‖ ≤ testCost ℓ * Reading.report_bound.choose := by
  let C := Reading.report_bound.choose
  have hc : 0 ≤ C := Reading.report_bound.choose_spec.1
  have hC := testCost_nn ℓ
  have ht := v.active
  have hu : v.old ≤ 1 := by linarith only [v.spans,v.small]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hc) ?_
  intro T
  rw [Real.norm_eq_abs,mul_assoc]
  refine v.pointForm_le ℓ x i p T (mul_nonneg hc (norm_nonneg T)) ?_
  refine (Complex.abs_re_le_norm _).trans ?_
  have hb : ‖(((v.old^3:ℝ):ℂ)*v.kernel T (baseAt x i p))‖ ≤ C*v.old*‖T‖ :=
    Reading.report_bound.choose_spec.2 ht hu T _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hb
  refine le_trans (b:=C*‖T‖/v.old^2) ?_ ?_
  · apply le_of_mul_le_mul_left _ (show 0 < v.old^3 by positivity)
    refine hb.trans_eq ?_
    field_simp
    ring
  change _ ≤ C*‖T‖/(t₀)^6
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (calc
      (t₀)^6 = ((t₀)^2)^3 := by ring
      _ ≤ v.old^3 := pow_le_pow_left₀ (sq_nonneg _) h _
      _ ≤ v.old^2 := pow_le_pow_of_le_one ht.le hu (by decide))

end Critical.Tangent.FreeSum.View
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinTracePointsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinTracePointsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinTracePointsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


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

def spinPointRate (hj : j < endIndex) (v : View (b.grid.cells ⟨j,hj⟩) A θ)
    (t : UnitTorus) (p : Atom) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) (z : ℕ → Ω) : (D₁) →L[ℝ] ℝ :=
  (v.pointForm (D₀*Real.log A) t i p).comp (b.turnTest j z)

omit [Nonempty Ω] [StandardBorelSpace Ω] in
theorem spin_point_maximum (hr : SpinTowerBudget h) (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    {v : View (b.grid.cells ⟨j,hj⟩) A θ} (hv : (1/((b.grid.cells ⟨j,hj⟩):ℝ))^2 ≤ v.old)
    (h₁ : Reading.report_bound.choose ≤ A) (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (t : UnitTorus) (p : Atom) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) (z : ℕ → Ω) :
    ‖b.spinPointRate hj v t p i z‖ ≤ M₀ := by
  have he : A ≤ Real.exp A := (by linarith only [Real.add_one_le_exp A])
  have hm := (v.spin_point_norm hv (D₀*Real.log A) t i p).trans
    (mul_le_mul ((spin_test_cost_low hq hu).trans he) (h₁.trans he) Reading.report_bound.choose_spec.1 (Real.exp_pos A).le)
  refine ((v.pointForm (D₀*Real.log A) t i p).opNorm_comp_le (b.turnTest j z)).trans <|
    (mul_le_mul hm (b.spin_uniform_turn hr j z) (norm_nonneg (b.turnTest j z)) (by positivity)).trans_eq ?_
  rw [Shot.speed,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

variable {b}

omit [Nonempty Ω] in
theorem SpinStable.points (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    {v : View (b.grid.cells ⟨j,hj⟩) A θ} {t : UnitTorus} (hpatt : b.SpinStable hj v t g κ Y)
    (hv : (1/((b.grid.cells ⟨j,hj⟩):ℝ))^2 ≤ v.old)
    (hr : SpinTowerBudget h) (h₁ : Reading.report_bound.choose ≤ A) (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (hg : 0 < g) (hM : 1 ≤ D₀)
    {p : Atom} (hp : p ∈ closure (FreeSum.patch (1/((b.grid.cells ⟨j,hj⟩):ℝ)) (D₀*Real.log A) 0)) :
    b.SpinTraces hj t g κ (b.spinPointRate hj v t p) := by
  obtain ⟨S,hS,hd,hz,hpair⟩ := hpatt.regular
  have hcap := zero_lt_one.trans_le hq.low
  have hcost := hpatt.point_cost.trans (div_le_div_of_nonneg_right (spin_cap hq hu)
    (by norm_num : (0:ℝ) ≤ 16))
  refine ⟨hpatt.positive,hpatt.small,?_,b.spin_point_maximum hr hj hv h₁ hq hu t p,
    S,hS,hd,?_,?_,?_⟩
  · intro i
    exact ((ContinuousLinearMap.compL ℝ (D₁) (Op) ℝ (v.pointForm (D₀*Real.log A) t i p)).continuous).comp_stronglyMeasurable
      (b.turnTest_meas j)
  · intro i
    filter_upwards [hz] with z hz
    intro hs'
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro u
    rw [Real.norm_eq_abs]
    refine ((hz hs').at_point hpatt.positive hpatt.size hg i p u).trans ?_
    calc
      _ = cellPrice A D₀ * Y * g * ‖u‖ := by unfold cellPrice View.testCost;ring
      _ ≤ ((K₀)/16)*g*‖u‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpatt.point_cost hg.le) (norm_nonneg u)
      _ = _ := by ring
  · intro i
    filter_upwards [hz] with z hz
    intro hs k u hb
    exact View.beam_point (hz hs) hpatt.positive hpatt.size hq.large hcost hg hM hpatt.wide hp hb
  intro i
  filter_upwards [hpair i] with z hz
  intro h₁ h₂ u
  let a := beams ((last)+1) (tile t i) ((((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/4) u
  exact (v.point_drop hq.large (mul_nonneg hg.le (norm_nonneg a)) (spin_test_cost_low hq hu)
    t i _ _ (hz h₁ h₂ u) hp).trans_eq (by ring)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
