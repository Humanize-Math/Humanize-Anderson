import Critical.AnnulusRateSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateLimitCostBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Shot

local instance annularRateLimitCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularRateLimitCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local

open scoped ScoreNoise





theorem scale_charge (q : Plan β) (hu : β ≤ 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ A in atTop, ∀ {g M : ℝ} {j : ℕ},
      0 ≤ g → M ≤ 2*A → (j:ℝ) ≤ q.setup.loss.K*A →
      let G := Real.exp (β/4*A)*g
      let F := C*A^4+25^4*Real.exp (β*M/200)
      (j:ℝ) * (q.setup.M*G*F^2*Real.exp (-β*A) +
        q.setup.M*G*(2/β)^2*Real.exp (-8*A)) ≤ g/16 := by
  let L := C+25^4
  let D := q.setup.loss.K*q.setup.M*(L^2+(2/β)^2)
  have hb := q.beta
  have ha := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℕ) (β/8)
    (by positivity)).eventually (ge_mem_nhds zero_lt_one)
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℕ) (β/2)
    (by positivity)).const_mul D)
  rw [mul_zero] at he
  filter_upwards [ha,he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    eventually_gt_atTop (0:ℝ)] with A ha he hA g M j hg hM hj G F
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    one_mul] at ha
  have hF : F ≤ L * Real.exp (β/8*A) := by
    unfold F L
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha hC) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hM hb.le,mul_pos hb hA])) (by positivity))
  have hM₀ := q.setup.nonneg
  have hk := q.setup.loss.pos
  have hF₀ : 0 ≤ F := by unfold F; positivity
  have hG : 0 ≤ G := mul_nonneg (Real.exp_pos _).le hg
  have h₁ : q.setup.M*G*F^2*Real.exp (-β*A) ≤
      q.setup.M*g*L^2*Real.exp (-(β/2)*A) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hF₀ hF 2) (mul_nonneg hM₀ hG)) (Real.exp_pos _).le).trans_eq ?_
    unfold G
    rw [show -(β/2)*A = β/4*A+(β/8*A+β/8*A) + -β*A by ring,
      Real.exp_add,Real.exp_add,Real.exp_add]
    ring
  have h₂ : q.setup.M*G*(2/β)^2*Real.exp (-8*A) ≤
      q.setup.M*g*(2/β)^2*Real.exp (-(β/2)*A) := by
    have hh : Real.exp (β/4*A)*Real.exp (-8*A) ≤ Real.exp (-(β/2)*A) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hu hA.le,hA]
    refine le_trans (b := q.setup.M*g*(2/β)^2*(Real.exp (β/4*A)*Real.exp (-8*A))) ?_
      (mul_le_mul_of_nonneg_left hh (by positivity))
    unfold G
    exact le_of_eq (by ring)
  rw [Real.rpow_natCast,pow_one] at he
  refine (mul_le_mul hj (add_le_add h₁ h₂) (by positivity) (by positivity)).trans ?_
  refine le_trans (b := D*(A*Real.exp (-(β/2)*A))*g) (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_right he hg).trans_eq (by ring))
  unfold D
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
