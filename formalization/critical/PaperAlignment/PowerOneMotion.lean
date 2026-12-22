import PaperAlignment.PowerFootprint
import Critical.TangentDuoSpinCosts
import Critical.TangentDuoSpinBeams
import Critical.TangentDuoSpinPrice

/-! A physical motion observed in a ball at any fixed center, before and after averaging. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTurnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1950000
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
local instance singleTurnSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance singleTurnBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ
open Cubic.Warm
set_option Elab.async false

/-- The actual, offset-dependent direction with the observation center held fixed. -/
theorem step_ball (hi : i < endIndex) [NeZero (b.grid.cells ⟨i,hi⟩)]
    (t x : UnitTorus) (hpatt : b.SpinSupply hi X H t) (hq : Shortage A θ D₀)
    (hc : Clearance A θ (c₁) (b.grid.cells ⟨i,hi⟩) (L₁))
    (hcol : colours (FreeSum.depth A (c₁))^2 ≤ Q₀)
    (hg : 0 < g) (hr : 0 ≤ ((load₀).D i X + Board.reserve A H/2))
    (hd : g/4 ≤ |b.spinDen i|) :
    Even.Bound (ν₀) 128 (fun z => beams ((last)+1) x (b.grid.scale i) (b.turnStep i X t z))
      ((Q₀)^6*((A^θ)⁻¹*(((load₀).D i X + Board.reserve A H/2))/g)) := by
  let n := b.grid.cells ⟨i,hi⟩
  let R := (c₁)*Real.log A/(n:ℝ)
  let I := footprint n R x t
  have hnn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hW : R ≤ (FreeSum.depth A (c₁):ℝ)/n :=
    (show R ≤ 2*R by linarith only [show 0 < R from hc.width]).trans hc.distance
  have hI : (I.card:ℝ) ≤ Q₀ := (footprint_card hW).trans hcol
  have hc' := b.beams_budget hi t hq.scale hpatt hq hc hg hr hd I hI
  have ht : b.grid.scale i ≤ R/4 := by
    unfold R
    rw [div_right_comm,le_div_iff₀ hnn,mul_comm]
    have hl := hq.scale
    linarith only [(b.turn_spacing hi).2,hl,mul_nonneg (abs_nonneg D₀) (zero_le_one.trans hl)]
  have he (k : FreeSum.Cell n) : ‖b.spinBasis hi t k‖ ≤ 1 :=
    (test_one (last) (FreeSum.tile t k) (inv_pos.mpr hnn)).le
  refine ⟨hc'.nn,?_,?_⟩
  · have hm := (b.turnStep_strong i X).comp_measurable
      (show Measurable (fun z : ℕ → Ω => (t,z)) from measurable_const.prodMk measurable_id)
    exact ((beams ((last)+1) x (b.grid.scale i)).continuous.comp_stronglyMeasurable hm).aestronglyMeasurable
  simp only [Nat.cast_ofNat]
  refine (eLpNorm_mono_ae ?_).trans hc'.bound
  filter_upwards [b.spinTotal_step hi X t,b.beams_primitive hi X t hq.scale] with z hstep hp
  rw [hstep,Real.norm_eq_abs]
  exact (whirl_footprint (b.ready.cells ⟨i,hi⟩)
    (fun j z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z)
    (b.spinNoise hi t) (b.spinBasis hi t)
    (fun j z => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t j z)
    (b.spinDen i) z x hc.width.le ht he (b.beams_basis hi t hq.scale) hp).trans (le_abs_self _)

theorem one_motion_ball (hi : i < endIndex) [NeZero (b.grid.cells ⟨i,hi⟩)]
    (x : UnitTorus) (hpatt : ∀ t, b.SpinSupply hi X H t) (hq : Shortage A θ D₀)
    (hc : Clearance A θ (c₁) (b.grid.cells ⟨i,hi⟩) (L₁))
    (hcol : colours (FreeSum.depth A (c₁))^2 ≤ Q₀)
    (hg : 0 < g) (hr : 0 ≤ ((load₀).D i X + Board.reserve A H/2))
    (hd : g/4 ≤ |b.spinDen i|) :
    let C₀ := (Q₀)^6*((A^θ)⁻¹*(((load₀).D i X + Board.reserve A H/2))/g)
    let T := beams ((last)+1) x (b.grid.scale i)
    (∀ t, Even.Bound (ν₀) 128 (fun z => T (b.turnStep i X t z)) C₀) ∧
      Even.Bound (ν₀) 128 (fun z => T (∫ t, b.turnStep i X t z)) C₀ := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  intro C₀ T
  have hp := fun t => b.step_ball hi t x (hpatt t) hq hc hcol hg hr hd
  exact ⟨hp,projected_average (by decide) (hp x).pos (b.turnStep i X) T
    (b.turnStep_strong i X) (b.turnStep_integrable i X) hp⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
