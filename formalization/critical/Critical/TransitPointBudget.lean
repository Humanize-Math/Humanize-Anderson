import Critical.TransitPointFactor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Tariff
variable {a b : Contact Y δ} {M E C X : ℝ} (t : Tariff a b M E C X)
local notation "F" => columnSize a C
local notation "P₀" => prepSize a b M C
local notation "J₀" => E*M*F

variable {H R : ℝ}

private theorem third (hx : 8 ≤ X) (hh : 0 ≤ H) :
    12*X^68 * H ≤ X^75*H/3 := by
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hx 7
  have ht : 12 ≤ X^7/3 := by linarith only [hp]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ X^68)) hh).trans_eq (by ring)

include t

theorem first_bill (hh : 0 ≤ H) :
    initialWeight a b P₀ * (H/b.S^3) ≤ X^75*H/3 := by
  have hx : 0 ≤ X := by linarith only [t.lower]
  have hs := b.positive
  have h₁ := t.positive.1
  have h₂ : (1/b.S)^3 ≤ (X^20)^3 :=
    pow_le_pow_left₀ (by positivity) t.scales _
  unfold initialWeight
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul t.left (right b) (sq_nonneg _) (by norm_num)) (sq_nonneg _))
      (show 0 ≤ H/b.S^3 by positivity)).trans ?_
  rw [show 4*b.S^2*P₀^2*(H/b.S^3) = 4*((P₀*b.S)^2 * (1/b.S)^3)*H by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num : (4:ℝ) ≤ 12)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) t.prep 2) h₂ (by positivity) (sq_nonneg _))
    (by positivity) (by norm_num)) hh).trans ?_
  exact le_trans (le_of_eq (by ring)) (third t.lower hh)

theorem last_bill (hh : 0 ≤ H) :
    updateWeight a F * (M*H) ≤ X^75*H/3 := by
  have hx : 1 ≤ X := by linarith only [t.lower]
  have hs := b.positive
  have hm := t.count
  have hM : M ≤ X*X^20 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul t.price t.scales (by positivity) (by linarith))
    field_simp
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 12)
      (by positivity : 0 ≤ X^25)) hh
  unfold updateWeight
  refine (mul_le_mul (mul_le_mul t.left (pow_le_pow_left₀ t.positive.2.1 t.col 2)
    (sq_nonneg _) (by norm_num)) (mul_le_mul_of_nonneg_right hM hh)
      (by positivity) (by positivity)).trans ?_
  refine le_trans (le_of_eq (by ring)) (he.trans ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 25 ≤ 68)) (by norm_num : (0:ℝ) ≤ 12)) hh).trans
    (third t.lower hh)

theorem leak_bill (hh : 0 ≤ H) (hr : 0 ≤ R) (he : E*R ≤ H) :
    tailWeight a b P₀ J₀ * R ≤ X^75*H/3 := by
  have hx : 1 ≤ X := by linarith only [t.lower]
  have hs := b.positive
  obtain ⟨hp,_,hj⟩ := t.positive
  have hz : J₀*b.S ≤ X^4 := t.residue.trans ((mul_le_of_le_one_left (by positivity)
    t.rem).trans (pow_le_pow_right₀ hx (by decide)))
  have h₁ : (2*P₀+J₀)*b.S ≤ 3*X^4 := by
    linarith only [hz,t.prep]
  have h₂ : J₀*b.S*R ≤ H*X^3 := by
    refine (mul_le_mul_of_nonneg_right t.residue hr).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  unfold tailWeight
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul t.left (right b) (sq_nonneg _) (by norm_num)) (by positivity)) hr).trans ?_
  rw [show 4*b.S^2*(J₀*(2*P₀+J₀))*R = 4*((J₀*b.S*R)*((2*P₀+J₀)*b.S)) by ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₁ (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [show 4*(H*X^3*(3*X^4))=12*X^7*H by ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 7 ≤ 68)) (by norm_num : (0:ℝ) ≤ 12)) hh).trans
    (third t.lower hh)

theorem budget (hh : 0 ≤ H) (hr : 0 ≤ R) (he : E*R ≤ H) :
    3*(initialWeight a b P₀ ^ 2*(H/b.S^3)^2 + tailWeight a b P₀ J₀ ^ 2*R^2 +
      updateWeight a F ^ 2*(M*H)^2) ≤ (X^75*H)^2 := by
  have := a.positive
  have := b.positive
  have := t.count
  obtain ⟨hp,hf,hj⟩ := t.positive
  rw [← mul_pow,← mul_pow,← mul_pow]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (pow_le_pow_left₀ (by unfold initialWeight; positivity) (t.first_bill hh) 2)
    (pow_le_pow_left₀ (by unfold tailWeight; positivity) (t.leak_bill hh hr he) 2))
    (pow_le_pow_left₀ (by unfold updateWeight; positivity) (t.last_bill hh) 2))
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)
end Tariff

end Gauge.Shot
end Critical.Shield.Method.Vary
