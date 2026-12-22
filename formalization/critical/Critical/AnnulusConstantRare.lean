import Critical.AnnulusConstantPrice
import Critical.MeterRegularCenter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularConstantRareBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance annularConstantRareSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularConstantRareBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local
open Shot (constantDirection)
open scoped ScoreNoise




include h in
theorem annular_coupling (ha : 1 ≤ A) : Real.exp (-A) ≤ w.2.1.2.1 := by
  have hh := h.inside.strength.1
  have hg := pos_of_mul_pos_left (Real.pi_pos.trans_le hh) (Real.sqrt_nonneg _)
  have he : Real.sqrt (-w.1) ≤ Real.exp A := by
    refine le_trans (Real.sqrt_le_iff.mpr ⟨(by linarith only [ha] : 0 ≤ A+1),?_⟩)
      (Real.add_one_le_exp _)
    nlinarith only [h.hi,ha]
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  exact (le_trans (by linarith only [Real.one_le_pi_div_two] : 1 ≤ Real.pi) hh).trans
    (mul_le_mul_of_nonneg_left he hg.le)

include h in
theorem annular_weight (ha : 1 ≤ A) : Real.exp (-(4*A)) ≤ w.2.1.2.1/4 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (h.annular_coupling ha) (by norm_num))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  have he : 4 ≤ Real.exp (3*A) := by linarith only [ha,Real.add_one_le_exp (3*A)]
  exact (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; ring_nf)

theorem calibration_budget (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      h.data.i.ε * φ.radius < 1 / 2 → ∀ j ≤ s.grid.k,
      (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-(crudePrice m+2)*A) →
      let K := ((motionBudget s:ℝ)*‖h.combined (coord (j+1)) j‖)
      ((K+|w.2.1.2.1|)*(2/β)^2) * (ν₀).real (h.safe j)ᶜ ≤ w.2.1.2.1/8 := by
  have hβ := q.beta
  filter_upwards [coord_small (W:=W) (B:=B) φ m,eventually_ge_atTop (1:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (16*(2/β)^2))]
    with A ha hu hex
  intro s w h hi j hj he K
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
  have h₁ : K*(2/β)^2 * (ν₀).real (h.safe j)ᶜ ≤ w.2.1.2.1/16 := by
    have hs : (β/2)^2 * Shot.speed m A * (2/β)^2 = Shot.speed m A := by
      field_simp
    refine (mul_le_mul ((mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans_eq hs)
      he (measureReal_nonneg) (Real.exp_pos _).le).trans ?_
    rw [Shot.speed,← Real.exp_add,le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
    refine le_trans ?_ hg
    have ht : 16 ≤ Real.exp (15*A) := by linarith only [Real.add_one_le_exp (15*A),hu]
    refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    change (H+16)*A + -_ * _ + _ ≤ _
    linarith only [hx,hy,hA]
  have h₂ : (2/β)^2 * (ν₀).real (h.safe j)ᶜ ≤ 1/16 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16),mul_comm _ 16,← mul_assoc]
    refine (mul_le_mul hex he measureReal_nonneg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hx,hy,hA]
  rw [mul_assoc w.2.1.2.1]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hp.le]

end Room
end Gauge
end Critical.Shield.Method.Vary
