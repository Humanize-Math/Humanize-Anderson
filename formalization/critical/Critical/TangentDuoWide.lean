import Critical.TangentDuoCover
import Critical.TangentDuoFlat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoWideTerminalResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Even
theorem terminal_average_256 (k : ℕ) (X : Column) :
    let V := b.terminalMotion k X
    Bound (ν₀) 256 (V.perturb.average (V.offset : Measure UnitTorus))
      (annularGain A 128*Real.exp (10*A)) := by
  intro V
  let Y := FlatTape.sampleRows b.grid (b.terminalWalk X k)
  exact Y.average_even W (h.channels (last)) (ρ:=(V.offset:Measure UnitTorus))
      (V.pairs.stencil (last)) (by decide:(128:ℕ)≠0) (Real.exp_pos _).le (by
        intro i t
        have hY : Measurable (Y.G i t) := (Y.measured i).comp
          (measurable_const.prodMk measurable_id)
        refine (Bound.constant (x:=Real.exp (10*A)) (Real.norm_of_nonneg
          (Real.exp_pos _).le).le).major hY.aestronglyMeasurable ?_
        exact .of_forall fun z => by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Y.bound i t z)

theorem terminal_response_256 (k : ℕ) (X : Column) (hl : l ≤ s.grid.k)
    (hg : (Room.motionBudget s:ℝ)*‖h.combined (coord ((last)+1)) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (ha : annularGain A 128 ≤ Real.exp (13*A)) :
    Capped (ν₀) 256 ((b.terminalMotion k X).response l) (Real.exp ((historyExponent m+39)*A)) := by
  let V := b.terminalMotion k X
  have he := b.terminal_average_256 k X
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hr : ∀ᵐ z ∂ν₀, ‖V.response l z‖ ≤
      Real.exp ((historyExponent m+16)*A)*‖V.perturb.average (V.offset : Measure UnitTorus) z‖ := by
    refine .of_forall fun z => ?_
    exact ((h.jointRate (coord ((last)+1)) l z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((h.jointRate_bound (coord ((last)+1)) hl z).trans
        (hg.trans hv)) (norm_nonneg _))
  refine (he.capped.weighted (Real.exp_pos _).le hr).mono ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add,←Real.exp_add]
  ring_nf

theorem terminal_scaled_256 (k : ℕ) (X : Column) (hl : l ≤ s.grid.k) {H : ℝ}
    (hg : (Room.motionBudget s:ℝ)*‖h.combined (coord ((last)+1)) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (ha : annularGain A 128 ≤ Real.exp (13*A))
    (hf : |Shot.factor A (r₀) w.2.1.2.1 X| ≤ H) :
    Capped (ν₀) 256 (b.terminalValue k X (b.terminalWalk X k) l)
      (Real.exp ((2*historyExponent m+60)*A)*H) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hh : 0 ≤ H := (abs_nonneg _).trans hf
  have hr : ∀ᵐ z ∂ν₀, ‖b.terminalValue k X (b.terminalWalk X k) l z‖ ≤
      H*‖(b.terminalMotion k X).response l z‖ := by
    refine .of_forall fun z => ?_
    change ‖c • (b.terminalMotion k X).response l z‖ ≤ _
    rw [_root_.norm_smul c ((b.terminalMotion k X).response l z),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
  refine ((b.terminal_response_256 k X hl hg ha).weighted hh hr).mono ?_
  rw [mul_comm H]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith only [historyExponent_nonneg m]) s.pos.le)) hh

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
