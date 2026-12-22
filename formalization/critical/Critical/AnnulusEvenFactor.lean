import Critical.AnnulusEvenCosts

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointFactorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




theorem row_upper (β M : ℝ) :
    ∀ᶠ A in atTop, ∀ {N θ}, Fit N A θ → rowCost β M N ≤ Real.exp (5*A) := by
  let c := Reading.report_bound.choose * (2*(|M|+1))^4 * 2 * (4/β^2)
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop c)] with A hc
  intro N θ h
  have he := (Real.log_le_sub_one_of_pos (zero_lt_one.trans h.positive)).trans
    ((sub_le_self _ zero_le_one).trans h.low)
  have ha := Real.add_one_le_exp A
  have hu : 2*(|M*Real.log N|+1) ≤ 2*(|M|+1)*Real.exp A := by
    rw [abs_mul,abs_of_pos (Real.log_pos h.positive)]
    have hi := mul_le_mul_of_nonneg_left (he.trans (by linarith only [ha] : A ≤ Real.exp A))
      (abs_nonneg M)
    have h₁ := Real.one_le_exp_iff.mpr (zero_le_one.trans (h.positive.le.trans h.low))
    linarith only [hi,h₁]
  unfold rowCost Shot.readingCost
  have hh := Reading.report_bound.choose_spec.1
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 4) hh)
    (by norm_num : (0:ℝ) ≤ 2)) (show (0:ℝ) ≤ 4/β^2 by positivity)).trans ?_
  rw [mul_pow (2*(|M|+1))]
  refine le_trans (le_of_eq (show _ = c*Real.exp A^4 by unfold c;ring)) ?_
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [←Real.exp_nat_mul,←Real.exp_add]
  push_cast
  ring_nf

theorem multiplier_upper (m : Method q.setup) (M : ℝ) :
    ∀ᶠ A in atTop, ∀ {N θ}, Fit N A θ →
      multiplier β M N A ((β/2)^2 * Shot.speed m A) ≤
        Real.exp ((historyExponent m+35)*A) := by
  filter_upwards [row_upper β M,annularGain_large 64,eventually_ge_atTop (1:ℝ)] with A hr ha he
  intro N θ hh
  have hβ : β ≤ 1 := q.setup.short
  have hu : (β/2)^2 ≤ 1 := by nlinarith only [hβ,q.beta]
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hu
  refine (add_le_add le_rfl (mul_le_mul (mul_le_mul hv ha
    (annularGain_nn _ _) (Real.exp_pos _).le) (hr hh) (rowCost_nn _ _ _)
      (by positivity))).trans ?_
  rw [←Real.exp_add,←Real.exp_add]
  let a := (historyExponent m+16)*A+13*A+5*A
  have hc := historyExponent_nonneg m
  have hp := zero_le_one.trans he
  have h₁ : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr (by unfold a;positivity)
  have h₂ : 2 ≤ Real.exp A := by linarith only [he,Real.add_one_le_exp A]
  refine (show 1+Real.exp a ≤ 2*Real.exp a by linarith only [h₁]).trans
    ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_)
  rw [←Real.exp_add]
  unfold a
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
