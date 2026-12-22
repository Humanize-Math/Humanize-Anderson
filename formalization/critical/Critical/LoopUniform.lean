import Critical.LoopTest
import PAM4D.HeatImages

/-! Bounded regularization of the covariance density on a
growing torus, uniformly down to time zero. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 410000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ}
open scoped ComplexConjugate
variable (ξ : X)

variable {L : ℝ}

private theorem short_image (hl : 2 ≤ L) (ht : 0 < t) :
    Real.exp (-L^2/(32*t)) ≤ 256*t^2 := by
  have hh : Real.exp (-(1/(16*t))) ≤ 16*t := by
    rw [Real.exp_neg,← one_div]
    have h₀ : 0 < 1/(16*t) := by positivity
    have h₁ := Real.add_one_le_exp (1/(16*t))
    have h₂ : 1/(16*t) ≤ Real.exp (1/(16*t)) := by linarith only [h₁]
    refine (one_div_le_one_div_of_le h₀ h₂).trans_eq ?_
    field_simp
  have he : -L^2/(32*t) ≤ -(1/(16*t)) + -(1/(16*t)) := by
    rw [show -(1/(16*t)) + -(1/(16*t)) = -4/(32*t) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith only [hl]) (by positivity)
  have hc := Real.exp_le_exp.mpr he
  rw [Real.exp_add,← sq] at hc
  exact hc.trans ((pow_le_pow_left₀ (Real.exp_pos _).le hh 2).trans_eq (by ring))

theorem uniform_image : ∃ C ≥ (0:ℝ), ∀ {L t : ℝ}, 2 ≤ L → 0 < t → t ≤ 1 →
    ∀ x : X, ‖x‖ ≤ L/2 → periodHeat4Real L t x ≤ euclideanHeat4 t x + C := by
  obtain ⟨C,hC,h⟩ := periodHeat4Real_local_image_error
  refine ⟨C*256,by positivity,?_⟩
  intro L t hl ht hu x hx
  have hh := (h hl ht hu x hx).trans (mul_le_mul_of_nonneg_left (short_image hl ht) hC)
  have he : |periodHeat4Real L t x - euclideanHeat4 t x| ≤ C*256 := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos ht)
    exact hh.trans_eq (by ring)
  linarith only [(abs_le.mp he).2]

theorem uniform_average :
    ∃ C ≥ (0:ℝ), ∀ {L t : ℝ}, 2 ≤ L → m.radius ≤ L/2 → 0 < t → t ≤ 1 →
      (∫ x, m.φ x * periodHeat4Real L t x) ≤ C := by
  obtain ⟨C,hC,h⟩ := uniform_image
  have hb := density_bound m
  refine ⟨m.bound+C,by positivity,?_⟩
  intro L t hl hx ht hu
  have hi := (euclideanHeat4_integrable ht).const_mul m.bound
  have hj := (density_int m).mul_const C
  have hp (x : X) : m.φ x * periodHeat4Real L t x ≤
      m.bound * euclideanHeat4 t x + m.φ x * C := by
    by_cases hz : m.radius < ‖x‖
    · simp only [m.support x hz,zero_mul,add_zero]
      exact mul_nonneg hb (euclideanHeat4_nonneg _ _)
    refine (mul_le_mul_of_nonneg_left (h hl ht hu x ((not_lt.mp hz).trans hx)) (m.nonneg x)).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (m.bounded _))
      (euclideanHeat4_nonneg _ _)) le_rfl
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (m.nonneg x) (periodHeat4Real_nonneg _ _ _)) (hi.add hj)
    (Eventually.of_forall hp)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_mul_const,m.mass,
    euclideanHeat4_integral ht,mul_one,one_mul]

end Critical.TwoLoop.Return
