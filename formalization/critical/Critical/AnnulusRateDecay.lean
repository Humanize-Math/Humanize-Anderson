import Critical.AnnulusRateCertified
import Critical.MeterRegularCenter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateDecayBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance annularRateDecaySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularRateDecayBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local
open Shot (constantDirection)
open scoped ScoreNoise





theorem cloud_decay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      h.data.i.ε * φ.radius < 1 / 2 → ∀ j ≤ s.grid.k, ∀ E : Set (ℕ → Ω),
      (ν₀).real E ≤ Real.exp (-(crudePrice m+2)*A) →
      let K := ((motionBudget s:ℝ)*‖h.combined (coord (j+1)) j‖)
      ((K+|w.2.1.2.1|)*(2/β)^2) * (ν₀).real E ≤ w.2.1.2.1 * Real.exp (-A) := by
  have hβ := q.beta
  filter_upwards [coord_small (W:=W) (B:=B) φ m,eventually_ge_atTop (1:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop ((2/β)^2))]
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
  have h₁ : K*(2/β)^2 * (ν₀).real E ≤ w.2.1.2.1 * Real.exp (-(2*A)) := by
    have hs : (β/2)^2 * Shot.speed m A * (2/β)^2 = Shot.speed m A := by
      field_simp
    refine (mul_le_mul ((mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans_eq hs)
      he (measureReal_nonneg) (Real.exp_pos _).le).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le))
    rw [Shot.speed,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    change (H+16)*A + -_ * _ ≤ _
    linarith only [hx,hy,hA]
  have h₂ : (2/β)^2 * (ν₀).real E ≤ Real.exp (-(2*A)) := by
    refine (mul_le_mul hex he measureReal_nonneg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hx,hy,hA]
  rw [mul_assoc w.2.1.2.1]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hp.le)).trans ?_
  rw [← mul_add,← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  have h₃ : 2 ≤ Real.exp A := by linarith only [hu,Real.add_one_le_exp A]
  exact (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add];congr 1;ring)

end Room
namespace Shot

theorem scale_decay (q : Plan β) (hu : β ≤ 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ A in atTop, ∀ {g M : ℝ} {j : ℕ},
      0 ≤ g → M ≤ 2*A → (j:ℝ) ≤ q.setup.loss.K*A →
      let G := Real.exp (β/8*A)*g
      let F := C*A^4+25^4*Real.exp (β*M/200)
      (j:ℝ) * (q.setup.M*G*F^2*Real.exp (-β*A) +
        q.setup.M*G*(2/β)^2*Real.exp (-8*A)) ≤ (g * Real.exp (-(β/8*A)))/16 := by
  filter_upwards [scale_charge q hu hC] with A ha g M j hg hM hj G F
  have he : G = Real.exp (β/4*A)*(g * Real.exp (-(β/8*A))) := by
    unfold G
    rw [mul_left_comm,← Real.exp_add,show β/4*A + -(β/8*A) = β/8*A by ring,mul_comm]
  rw [he]
  exact ha (mul_nonneg hg (Real.exp_pos _).le) hM hj

end Shot
end Gauge
end Critical.Shield.Method.Vary
