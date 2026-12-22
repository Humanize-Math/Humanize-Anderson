import Critical.AnnulusBallCensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallArithFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H


def loss (o p v : ℕ) (A c η H : ℝ) :=
  A^p*(A^(12+o*3)*((A^(32+v))⁻¹*H)+Real.exp ((c+25-η)*A)*H)+(A^(32+v))⁻¹*H

def order (o p : ℕ) := p+(12+o*3)+2

def driftSource (A γ : ℝ) (X : TangentV) := Real.exp (-(γ/512)*A) * ‖X.2.2.2‖

theorem loss_eventually (o p n : ℕ) :
    ∀ᶠ A in atTop, ∀ {H c η : ℝ}, 0 ≤ H → c+26 ≤ η →
      ((2*n+1 : ℕ):ℝ)*loss o p (order o p) A c η H ≤ (A^32)⁻¹*H := by
  let r := order o p
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(32+r)) 1
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [ht,eventually_ge_atTop (3*((2*n+1:ℕ):ℝ)),eventually_ge_atTop (1:ℝ)]
    with A ha hb hA H c η hH he
  have hx := zero_lt_one.trans_le hA
  have hu : Real.exp ((c+25-η)*A) ≤ (A^(32+r))⁻¹ := by
    refine le_trans (b:=Real.exp (-A)) (Real.exp_le_exp.mpr ?_) ?_
    · linarith only [mul_le_mul_of_nonneg_right he hx.le]
    rw [←one_div,le_div_iff₀ (by positivity),mul_comm]
    simpa only [Real.rpow_natCast,neg_one_mul] using ha
  let P := A^(12+o*3)
  let Y := (A^(32+r))⁻¹*H
  have hP : 1 ≤ P := one_le_pow₀ hA
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hv : loss o p (order o p) A c η H ≤ 3*(A^p*(P*Y)) := by
    have h₁ : Y ≤ P*Y := le_mul_of_one_le_left hY hP
    have h₂ : P*Y ≤ A^p*(P*Y) := le_mul_of_one_le_left
      (mul_nonneg (zero_le_one.trans hP) hY) (one_le_pow₀ hA)
    have h₃ : Real.exp ((c+25-η)*A)*H ≤ P*Y :=
      (mul_le_mul_of_nonneg_right hu hH).trans h₁
    change A^p*(P*Y+Real.exp ((c+25-η)*A)*H)+Y ≤ _
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (pow_nonneg hx.le p)]
  refine (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans ?_
  have h₁ : 3*((2*n+1:ℕ):ℝ) ≤ A^2 := hb.trans (le_self_pow₀ hA (by decide))
  rw [←mul_assoc,mul_comm _ (3:ℝ)]
  refine (mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (pow_nonneg hx.le p) (mul_nonneg (zero_le_one.trans hP) hY))).trans_eq ?_
  unfold P Y r order
  simp only [pow_add,mul_inv]
  field_simp
  ring

theorem kinetic_eventually {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ A in atTop, ∀ X : TangentV,
      Real.exp (-(γ/256)*A)*‖X.2.2.2‖ ≤ (A^32)⁻¹*driftSource A γ X := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(32:ℕ)) (γ/512)
    (by positivity)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with A ha hA X
  have he : Real.exp (-(γ/512)*A) ≤ (A^32)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity),mul_comm]
    simpa only [Real.rpow_natCast] using ha
  change _ ≤ (A^32)⁻¹*(Real.exp (-(γ/512)*A)*_)
  rw [show -(γ/256)*A = -(γ/512)*A+ -(γ/512)*A by ring,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
