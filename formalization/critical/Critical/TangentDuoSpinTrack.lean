import Critical.TangentDuoSpinTower
import Critical.AnnulusFreeMissingPlane
import Critical.AnnulusFreeGradientPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinTrackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinTrackSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinTrackBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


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

def fullSpin (hj : j < endIndex) (v : View (b.grid.cells ⟨j,hj⟩) A θ)
    (t : UnitTorus) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) (z : ℕ → Ω) : D₁ →L[ℝ] ℝ :=
  (v.rawForm t i).comp (b.turnTest j z)

private theorem spin_column_compose {E D Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Z → D →L[ℝ] E} (h : Integrable T μ) (a : E →L[ℝ] ℝ) :
    Integrable (fun z => a.comp (T z)) μ :=
  ContinuousLinearMap.integrable_comp (𝕜:=ℝ) (H:=D →L[ℝ] E) (E:=D →L[ℝ] ℝ)
    (φ:=T) (ContinuousLinearMap.compL ℝ D E ℝ a) h



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem fullSpin_integrable (hj : j < endIndex) (v : View (b.grid.cells ⟨j,hj⟩) A θ)
    (t : UnitTorus) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) :
    Integrable (b.fullSpin hj v t i) (ν₀) := by
  exact spin_column_compose (D:=(D₁)) (E:=(Op)) (T:=b.turnTest j)
    (b.turnTest_regular j).1 (v.rawForm t i)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_order_high (hj : j < endIndex) (hl : 400 ≤ Real.log A) :
    ((b.grid.cells ⟨j,hj⟩):ℝ) ≤ Real.exp A := by
  have hn := (b.turn_spacing hj).2
  have hs : Real.exp (-A)*2 ≤ b.grid.scale j := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (b.grid.ordered (Nat.zero_le j)))
    rw [b.grid.first,Radii.firstTime,Real.exp_log (b.grid.fit.pos (Nat.zero_le _))]
    refine le_trans ?_ (b.grid.fit.brackets (Nat.zero_le _)).1
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),b.grid.fit.time_zero,Real.exp_add]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith only [hl]) (Real.add_one_le_exp _))
      (Real.exp_pos _).le
  have he := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (b.grid.cells ⟨j,hj⟩))).trans hn
  rw [Real.exp_neg,←mul_assoc] at he
  have hle : ((b.grid.cells ⟨j,hj⟩):ℝ) * (Real.exp A)⁻¹ ≤ 1 := by linarith only [he]
  rwa [←div_eq_mul_inv, div_le_one (Real.exp_pos A)] at hle

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_cap (hq : Shortage A θ D₀) (hu : θ ≤ 1) : localCap A θ ≤ A := by
  exact Real.rpow_le_self_of_one_le hq.large (by linarith only [hu] : θ/512 ≤ 1)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_maximum (hr : SpinTowerBudget h) (hj : j < endIndex)
    (h₁ : Reading.report_bound.choose ≤ A) (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (t : UnitTorus) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) (z : ℕ → Ω) :
    ‖b.spinRate hj t i z‖ ≤ M₀ := by
  have hh : 0 ≤ cellPrice A D₀ := by unfold cellPrice; positivity
  have ht := Turn.stop_nonneg
  have hc : cellPrice A D₀ ≤ A := by
    refine le_trans ?_ (hq.budget.trans (spin_cap hq hu))
    exact le_mul_of_one_le_left hh (by linarith only [ht])
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hm : Shot.readingCost (D₀*Real.log A) ≤ Real.exp A * Real.exp A :=
    mul_le_mul (h₁.trans he) (hc.trans he) hh (Real.exp_pos A).le
  refine (b.spin_absolute hr hj t i z).trans
    ((mul_le_mul_of_nonneg_right hm (show 0 ≤ Shot.speed m A from (Real.exp_pos _).le)).trans_eq ?_)
  rw [Shot.speed,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_pair_maximum (hr : SpinTowerBudget h) (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    {v : View (b.grid.cells ⟨j,hj⟩) A θ} (hv : (1/((b.grid.cells ⟨j,hj⟩):ℝ))^2 ≤ v.old)
    (h₁ : Reading.report_bound.choose ≤ A) (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (hl : 400 ≤ Real.log A)
    (t : UnitTorus) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) (z : ℕ → Ω) :
    ‖b.spinRate hj t i z - b.fullSpin hj v t i z‖ ≤ Real.exp ((historyExponent m+24)*A) ∧
    ‖b.fullSpin hj v t i z‖ ≤ Real.exp ((historyExponent m+24)*A) := by
  have hh := hidden_cost (P:=historyExponent m) hq.large le_rfl h₁
    (b.spin_order_high hj hl) (Nat.cast_nonneg _)
  have he := ((v.rawForm t i).opNorm_comp_le (b.turnTest j z)).trans
    (mul_le_mul (v.spin_raw_le hv t i) (b.spin_uniform_turn hr j z)
      (norm_nonneg _) (mul_nonneg Reading.report_bound.choose_spec.1 (by positivity)))
  exact ⟨(norm_sub_le _ _).trans ((add_le_add (b.spin_maximum hr hj h₁ hq hu t i z) he).trans hh),
    he.trans ((le_add_of_nonneg_left (Real.exp_pos _).le).trans hh)⟩


structure SpinRates (hj : j < endIndex) (v : View (b.grid.cells ⟨j,hj⟩) A θ)
    (t : UnitTorus) (g κ : ℝ) : Prop where
  positive : 0 < κ
  small : decayPrice positive ≤ A
  rare : ∀ i, ∃ E : Set (ℕ → Ω), MeasurableSet E ∧
    (∀ᵐ z ∂ν₀, z ∉ E → ‖b.spinRate hj t i z‖ ≤ (K₀)/8*g/2) ∧ (ν₀).real E ≤ S₁
  cut : ∀ i k, Even.Bound (ν₀) 2 (fun z =>
    (b.spinRate hj t k z - b.fullSpin hj v t k z).comp
      (beams ((last)+1) (tile t i) (((c₁)*Real.log A/(b.grid.cells ⟨j,hj⟩:ℝ))/16)))
        ((g/A^11 * Real.exp (-κ * FreeSum.separation t i k) +
          Real.sqrt ((S₁)*(M₀)/((K₀)/8*g/2))*(M₀))/2)
  outside : ∀ i k, ((c₁)*Real.log A/(b.grid.cells ⟨j,hj⟩:ℝ))/8 < dist (tile t i) (tile t k) →
    Even.Bound (ν₀) 2 (fun z => (b.fullSpin hj v t k z).comp
      (beams ((last)+1) (tile t i) (((c₁)*Real.log A/(b.grid.cells ⟨j,hj⟩:ℝ))/16)))
        ((g/A^11 * Real.exp (-κ * FreeSum.separation t i k) +
          Real.sqrt ((S₁)*(M₀)/((K₀)/8*g/2))*(M₀))/2)


variable {b}
omit [Nonempty Ω] in
theorem SpinStable.rates (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    {v : View (b.grid.cells ⟨j,hj⟩) A θ} {t : UnitTorus} (hpat : b.SpinStable hj v t g κ Y)
    (hv : (1/((b.grid.cells ⟨j,hj⟩):ℝ))^2 ≤ v.old)
    (he : ∀ i T, b.spinProbe hj t i T = v.cellMean (D₀*Real.log A) t T i)
    (hr : SpinTowerBudget h) (h₁ : Reading.report_bound.choose ≤ A) (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (hl : 400 ≤ Real.log A) (hg : 0 < g) (ht : g ≤ 1) (hM : 1 ≤ D₀) :
    b.SpinRates hj v t g (κ/128) := by
  obtain ⟨S,hS,hd,hz,_⟩ := hpat.regular
  have ha := hq.large
  have hc := zero_lt_one.trans_le hq.low
  have hu' := spin_cap hq hu
  have he' : localCap A θ ≤ Real.exp A := hu'.trans
    (by linarith only [Real.add_one_le_exp A])
  have hcost := hpat.cost.trans (div_le_div_of_nonneg_right hu' (by norm_num : (0:ℝ) ≤ 16))
  have hn := zero_lt_one.trans_le hq.large
  have hm := b.spin_pair_maximum hr hj hv h₁ hq hu hl t
  refine ⟨by have := hpat.positive; positivity,hpat.small,?_,?_,?_⟩
  · intro i
    refine ⟨S,hS,?_,hd⟩
    filter_upwards [hz] with z hz
    intro hs
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro u
    change |b.spinProbe hj t i (b.turnTest j z u)| ≤ _
    rw [he]
    refine ((hz hs).cut hpat.positive hpat.size hg i u).trans ?_
    calc
      _ = decayVolume hpat.positive * Y * g * ‖u‖ := by ring
      _ ≤ ((K₀)/16)*g*‖u‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpat.cost hg.le) (norm_nonneg u)
      _ = _ := by ring
  · intro i k
    refine projected_exception ha (historyExponent_nonneg m) hc he' hg ht hS hd
      ((b.spinRate_integrable hj t k).sub (b.fullSpin_integrable hj v t k))
      (fun z => (hm k z).1)
      (beams ((last)+1) (tile t i) (((c₁)*Real.log A/(b.grid.cells ⟨j,hj⟩:ℝ))/16)) (beam_norm _ _ _)
      (show 0 ≤ g/A^11*Real.exp (-(κ/128)*FreeSum.separation t i k) by positivity) ?_
    filter_upwards [hz] with z hz
    intro hs u
    simp only [Pi.sub_apply,ContinuousLinearMap.sub_apply,spinRate,fullSpin,
      ContinuousLinearMap.comp_apply,he,View.rawForm_apply]
    exact View.missing_plane (hz hs) hpat.positive hpat.size hq.large hcost hg hM hpat.wide i k u
  intro i k hk
  refine projected_exception ha (historyExponent_nonneg m) hc he' hg ht hS hd
    (b.fullSpin_integrable hj v t k) (fun z => (hm k z).2)
    (beams ((last)+1) (tile t i) (((c₁)*Real.log A/(b.grid.cells ⟨j,hj⟩:ℝ))/16)) (beam_norm _ _ _)
    (show 0 ≤ g/A^11*Real.exp (-(κ/128)*FreeSum.separation t i k) by positivity) ?_
  filter_upwards [hz] with z hz
  intro hs u
  simp only [fullSpin,ContinuousLinearMap.comp_apply,View.rawForm_apply]
  exact View.far_plane (hz hs) hpat.positive hpat.size hq.large hcost hg hM hpat.wide hk u

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
