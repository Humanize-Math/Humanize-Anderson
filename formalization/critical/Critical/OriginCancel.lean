import Critical.OriginTerms

/-! Cancellation of the zero-mode terms in the variance derivative
after solving the mass equation. The derivative of the lattice sum
is kept separate from the derivative of the bare coupling. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

namespace Terms
variable {p : Terms} (h : p.Bounds C t g ℓ d) (hs : Small t g ℓ)
include h hs

theorem drift_size (hw : |w| ≤ (2+C)*(g^2)^2) :
    |p.drift g 0 w| ≤ C/4*(g*ℓ^2)^2 := by
  have hc : 0 ≤ C := by linarith only [h.large]
  rw [drift,sub_zero]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg g)]
  refine (add_le_add (mul_le_mul (quadratic h hs hw).2 h.I
    (abs_nonneg _) (sq_nonneg _)) (mul_le_mul_of_nonneg_left h.jetI (sq_nonneg _))).trans ?_
  rw [show g^2*(C/8*ℓ^2)+g^2*(C/8*ℓ^2)=C/4*g^2*ℓ^2 by ring,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hs.lower (by decide : 2 ≤ 4) |>.trans_eq (pow_mul ℓ 2 2))
    (by positivity)

theorem moving_weight (hw : |w| ≤ (2+C)*(g^2)^2) :
    |2*g^2*w*p.B| ≤ 2*((g^2)^2*(t^2)⁻¹) := by
  have ht := zero_lt_one.trans_le hs.unit
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*g^2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (quadratic h hs hw).1 (by positivity))
    h.B (abs_nonneg _) (by positivity)).trans ?_
  rw [show 2*g^2*(t*(g^2)^2)*t^4 = 2*((g^2)^2*(g^2*t^5)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hs.shrink (by decide : 5+2 ≤ 30)) (sq_nonneg _)) zero_le_two

theorem correction (hw : |w| ≤ (2+C)*(g^2)^2)
    (hf : |p.drift g a w| ≤ g^2*(t^2)⁻¹) :
    |4*p.zero*(w*p.linear g + g^2*p.drift g a w)| ≤ 12*((g^2)^2*(t^2)⁻¹) := by
  have ht := zero_lt_one.trans_le hs.unit
  have h₁ : |w*p.linear g| ≤ 2*((g^2)^2*(t^2)⁻¹) := by
    rw [abs_mul]
    refine (mul_le_mul (quadratic h hs hw).1 (linear_size h hs)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [show t*(g^2)^2*(2*t^5*g^2)=2*((g^2)^2*(g^2*t^6)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hs.shrink (by decide : 6+2 ≤ 30)) (sq_nonneg _)) zero_le_two
  have h₂ : |g^2*p.drift g a w| ≤ (g^2)^2*(t^2)⁻¹ := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg g)]
    exact (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans_eq (by ring)
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h.zero (by norm_num))
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
end Terms

end Critical.Tangent.Origin
