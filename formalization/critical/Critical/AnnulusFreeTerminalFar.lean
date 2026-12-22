import Critical.AnnulusFreeTerminalAxis
import Critical.AnnulusFreeTerminalWest
import Critical.AnnulusFreeTerminalAperture
import Critical.TangentDuoTurnFar
import Critical.SpatialRestartOrbitTerminalPressure


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeTerminalFarInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance freeTerminalFarSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeTerminalFarBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


theorem spin_far (q : Plan β) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} {h : s.Room w} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      ReadySwitch s → 1 ≤ θ*Real.log A → ∀ {i : ℕ} (hi : i < b.grid.part.count)
      {X : Column} {H : ℝ}, 0 < H →
      b.EarlierSize i X (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) (Shot.factor A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) H c →
      ∀ p : Atom, A^2*(1/(b.grid.cells ⟨i,hi⟩:ℝ)) < dist p.1 p.2 →
        let S := h.safe (s.grid.firstFace (b.grid.atTime i))
        let F := fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict S) 128 F (Real.exp (-31*A)*H) ∧
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict S) 2 F (Real.exp (-31*A)*H) := by
  obtain ⟨γ,hγ,hs⟩ := Room.spin_aperture q Ω
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) β q.beta).eventually
    (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hs,turn_cost hγ c 31,eventually_ge_atTop (65538:ℝ),he]
    with A hs hprice ha he P W φ B m s w h θ D₀ b hr hl i hi X H hH hv p hfar S F
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  let r := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
  let t := b.grid.atTime i
  let y := A^2/65538*Real.exp t
  have ht : Real.exp t ≤ 2*r := by
    unfold r
    rw [←mul_div_assoc,mul_one]
    exact (le_div_iff₀' hn).mpr (b.turn_spacing hi).2
  have hf : 32769*y < dist p.1 p.2 := by
    apply lt_of_le_of_lt _ hfar
    unfold y
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg A)]
  have he' : 9*(256*y) ≤ 1 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
    unfold y
    linarith only [he,mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (b.grid.interval i).2) (sq_nonneg A)]
  let v := forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X
  have hv' : ‖kinetic v.2.1‖ ≤ Real.exp (c*A)*H :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv.1)))
  have hp : H+‖kinetic v.2.1‖+2*(Real.exp (c*A)*H) ≤ Real.exp ((c+3)*A)*H := by
    have h₁ := le_mul_of_one_le_left hH.le (Real.one_le_exp_iff.mpr (mul_nonneg hc s.pos.le))
    have h₂ : 4 ≤ Real.exp (3*A) := by linarith only [ha,Real.add_one_le_exp (3*A)]
    rw [show (c+3)*A = 3*A+c*A by ring,Real.exp_add,mul_assoc]
    linarith only [hv',h₁,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ Real.exp (c*A)*H by positivity)]
  let u := s.flat_shot b.grid i
  have hb := b.spin_west ha u (b.front_end hi hl).2 hv hH (hs h u.bound u.arc hr he') p hf
  have h₁ : Capped ((Seed.product P : Measure (ℕ → Ω)).restrict S) 128 F (Real.exp (-31*A)*H) := by
    refine hb.mono ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hprice hH.le
  refine ⟨h₁,?_⟩
  have hS : MeasurableSet S := h.safe_meas u.bound
  obtain ⟨Z,hZ,hz⟩ := h₁
  refine ⟨S.indicator Z,((hZ.indicator hS).limit (by decide)).mono_measure
    Measure.restrict_le_self,?_⟩
  filter_upwards [hz,ae_restrict_mem hS] with z hz' hz''
  rwa [Set.indicator_of_mem hz'']

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
