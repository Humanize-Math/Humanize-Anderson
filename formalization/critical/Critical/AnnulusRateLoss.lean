import Critical.AnnulusConstantRare
import Critical.MeterRegularCenter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateLossBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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

namespace Room

variable (h : s.Room w)
local instance annularRateLossSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularRateLossBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local
open Shot (constantDirection)
open scoped ScoreNoise




theorem cloud_budget (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      h.data.i.ε * φ.radius < 1 / 2 → ∀ j ≤ s.grid.k, ∀ E : Set (ℕ → Ω),
      (ν₀).real E ≤ Real.exp (-(crudePrice m+2)*A) →
      let K := ((motionBudget s:ℝ)*‖h.combined (coord (j+1)) j‖)
      ((K+|w.2.1.2.1|)*(2/β)^2) * (ν₀).real E ≤ w.2.1.2.1/16 := by
  have hβ := q.beta
  filter_upwards [coord_small (W:=W) (B:=B) φ m,eventually_ge_atTop (1:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (32*(2/β)^2))]
    with A ha hu hex
  intro s w h hi j hj E he K
  have hA := zero_lt_one.trans_le hu
  let H := historyExponent m
  have hH : 0 ≤ H := historyExponent_nonneg m
  have hh : 108+2*H ≤ crudePrice m := le_max_right _ _
  have hx := mul_le_mul_of_nonneg_right hh hA.le
  have hy := mul_nonneg hH hA.le
  have hg := h.annular_coupling hu
  have hp := (Real.exp_pos _).trans_le hg
  rw [abs_of_pos hp,add_mul,add_mul]
  have h₀ : K ≤ (β/2)^2 * Shot.speed m A := ha h hi (j+1) j hj
  have h₁ : K*(2/β)^2 * (ν₀).real E ≤ w.2.1.2.1/32 := by
    have hs : (β/2)^2 * Shot.speed m A * (2/β)^2 = Shot.speed m A := by
      field_simp
    refine (mul_le_mul ((mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans_eq hs)
      he (measureReal_nonneg) (Real.exp_pos _).le).trans ?_
    rw [Shot.speed,← Real.exp_add,le_div_iff₀ (by norm_num : (0:ℝ) < 32)]
    refine le_trans ?_ hg
    have ht : 32 ≤ Real.exp (31*A) := by linarith only [Real.add_one_le_exp (31*A),hu]
    refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    change (H+16)*A + -_ * _ + _ ≤ _
    linarith only [hx,hy,hA]
  have h₂ : (2/β)^2 * (ν₀).real E ≤ 1/32 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm _ 32,← mul_assoc]
    refine (mul_le_mul hex he measureReal_nonneg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hx,hy,hA]
  rw [mul_assoc w.2.1.2.1]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hp.le]

end Room
end Gauge
end Critical.Shield.Method.Vary
