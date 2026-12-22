import Critical.TransitHeatAlarm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatDiscountInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room

/-- Enough back-propagation accuracy to pay the high-frequency remainder. -/
def heatReserve (m : Method q.setup) : ℝ :=
  historyExponent m + 22 + |crudePrice m| + 90 + β

theorem heatReserve_pos (m : Method q.setup) : 0 < heatReserve m := by
  unfold heatReserve
  have := historyExponent_nonneg m
  have := q.beta
  positivity

theorem polynomial_margin (C : ℝ) (p : ℕ) {b r : ℝ} (hb : r < b) :
    ∀ᶠ A : ℝ in atTop, C * A^p * Real.exp (-b*A) ≤ Real.exp (-r*A) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p:ℝ)
    (b-r) (sub_pos.mpr hb)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with A ha
  have he : C * (A^p * Real.exp (-(b-r)*A)) ≤ 1 := by
    simpa only [Real.rpow_natCast,neg_mul] using ha
  rw [show -b*A = -(b-r)*A + -r*A by ring,Real.exp_add,← mul_assoc, mul_assoc C]
  exact mul_le_of_le_one_left (Real.exp_pos _).le he

theorem reserve_price (m : Method q.setup) :
    ∀ᶠ A : ℝ in atTop, ∀ {j : ℕ}, ((j+1:ℕ):ℝ) ≤ q.setup.loss.K*A →
      let X := Real.exp (2*A)
      let η := heatReserve m
      let Z := ((j+1:ℕ):ℝ)*(2*(1+faceReserve m (crudePrice m) A+faceReserve m (crudePrice m) A))
      Real.exp (-η*A)*((X^3)^14*Z) + 2*Real.exp (-η*A)*Z ≤ Real.exp (-(β/3)*A) := by
  have hβ := q.beta
  filter_upwards [eventually_ge_atTop (0:ℝ), polynomial_margin (18*q.setup.loss.K) 1
    (by linarith : β/3 < 6+β)] with A hA hT j hj X η Z
  let R := faceReserve m (crudePrice m) A
  have hh := historyExponent_nonneg m
  have hr : 1 ≤ R := Real.one_le_exp_iff.mpr (by positivity)
  have he : Z ≤ 6*q.setup.loss.K*A*R := by
    change ((j+1:ℕ):ℝ)*(2*(1+R+R)) ≤ _
    have hl := q.setup.loss.pos
    exact (mul_le_mul hj (by linarith : 2*(1+R+R) ≤ 6*R)
      (by linarith) (by positivity)).trans_eq (by ring)
  have hy : 1 ≤ (X^3)^14 := one_le_pow₀ (one_le_pow₀
    (Real.one_le_exp_iff.mpr (by positivity)))
  have hz : 0 ≤ Z := by unfold Z faceReserve; positivity
  have hg : Real.exp (-η*A)*((X^3)^14*Z) + 2*Real.exp (-η*A)*Z ≤
      Real.exp (-η*A)*(3*(X^3)^14*Z) := by
    have hu := mul_le_mul_of_nonneg_right hy (mul_nonneg (Real.exp_pos (-η*A)).le hz)
    linarith only [hu]
  refine hg.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 3*(X^3)^14 by positivity)) (Real.exp_pos _).le).trans (le_trans ?_ hT))
  rw [pow_one]
  have hx : Real.exp (-η*A)*(X^3)^14*R = Real.exp (-(6+β)*A) := by
    unfold X R η faceReserve heatReserve
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [← hx]
  exact le_of_eq (by ring)

end Room


end Gauge
end Critical.Shield.Method.Vary
