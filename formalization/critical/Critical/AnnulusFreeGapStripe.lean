import Critical.TangentDuoSpinClips
import Critical.AnnulusFreeRareField
import Critical.SpatialRestartOrbitTerminalGreen
import Critical.ContactEighthState

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapStripeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000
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
local instance freeGapStripeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapStripeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even
local notation "rad" => b.grid.scale i
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance freeGapStripeVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_stripe_meas (hi : i < endIndex) (v : View ((b.grid.cells ⟨i,hi⟩)) A θ)
    (t : UnitTorus) (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) :
    Measurable (fun z => v.raw t (b.spinBackground i z) j) := by
  let f (p : Atom) z := (v.kernel (b.spinBackground i z) p).re
  have hm : Measurable (Function.uncurry f) := by
    refine measurable_uncurry_of_continuous_of_measurable ?_ ?_
    · intro z
      exact Complex.continuous_re.comp (v.kernel_cont _)
    · intro p
      let g : UnitTorus → UnitTorusL2 := physicalHeatVector (show 0 < v.old/16 by linarith only [v.active])
      have h := (b.front i).field_meas (g p.2)
      change Measurable (fun z => (⟪g p.1, -((b.front i).field z (g p.2))⟫_ℂ).re)
      exact Complex.continuous_re.measurable.comp ((innerSL ℂ (g p.1)).continuous.measurable.comp h.neg)
  simp_rw [View.raw_stripe]
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_left.measurable

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_width (hi : i < endIndex) :
    1/(((b.grid.cells ⟨i,hi⟩)):ℝ) ≤ rad ∧ rad ≤ 2*(1/(((b.grid.cells ⟨i,hi⟩)):ℝ)) := by
  have hn : (0:ℝ) < (b.grid.cells ⟨i,hi⟩) := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  rw [←mul_div_assoc (2:ℝ),mul_one]
  exact ⟨(div_le_iff₀' hn).mpr (b.turn_spacing hi).1,
    (le_div_iff₀' hn).mpr (b.turn_spacing hi).2⟩

private theorem round_decay {r u : ℝ} (hr : 0 < r) (ha : r ≤ u) (hb : u ≤ 2*r)
    {D γ : ℝ} (hd : 0 ≤ D) (hg : 0 < γ) {d : ℝ} (hw : 0 ≤ d) :
    D/u^6*Real.exp (-γ*(d/u)) ≤ D/r^6 * Real.exp (-(γ/2)*(d/r)) := by
  have hu := hr.trans_le ha
  have h₁ : D/u^6 ≤ D/r^6 := div_le_div_of_nonneg_left hd (by positivity) (by gcongr)
  refine mul_le_mul h₁ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  have he := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hw hu hb) hg.le
  linarith only [he,show γ*(d/(2*r)) = γ/2*(d/r) by field_simp]

theorem spin_background_charge (q : Plan β) :
    ∃ D : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A θ D₀ : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} {h : s.Room w} (b : FlatBoard h θ D₀)
      {i : ℕ} (hi : i < b.grid.part.count),
      8 ≤ β*A → ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
      (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (z : ℕ → Ω),
      |(b.turnView hi hl hu).raw t (b.spinBackground i z) j| ≤ D := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨D,γ,hD,hγ,hv⟩ := window_price q.beta hc
  have hγ' : 0 < γ/2 := by positivity
  refine ⟨decayVolume hγ'*D,?_⟩
  intro Ω _ P W φ B A θ D₀ m s w h b i hi hs hl hu t j z
  let a := b.front i
  let r := b.grid.scale i
  let p := s.flat_shot b.grid i
  letI := b.turn_pos hi
  have hr : 0 < r := Real.exp_pos _
  have he : Real.exp (-a.s) = r := by change Real.exp (- -b.grid.atTime i) = _;rw [neg_neg];rfl
  have hb : Decay.Prepared (a.b.V z) (Real.exp (-a.s)) heatCost := by
    rw [he]
    exact h.prior_prepared p.bound p.arc hr (show a.S = r^2 from by change (Real.exp (-a.s))^2 = r^2;rw [he]) z
  refine View.raw_stripe_bound _ _ _ _ hγ' hD.le ?_
  intro u _
  have hx := hv a h.cube rfl (b.front_slender hi.le hs) z hb u
  dsimp only at hx
  rw [he] at hx
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖physicalHeatSmoothedKernel (warm_pos a.positive) (-a.field z) u‖ ≤ _
  rw [physicalHeatSmoothedKernel,ContinuousLinearMap.neg_apply,inner_neg_right,norm_neg]
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast NeZero.pos _
  exact hx.trans (round_decay (one_div_pos.mpr hn) (b.spin_width hi).1 (b.spin_width hi).2
    hD.le hγ dist_nonneg)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
