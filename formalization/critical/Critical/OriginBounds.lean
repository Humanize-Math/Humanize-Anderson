import Critical.OriginWick

/-! Bounds for the five Wick coefficients and the scalar heat
weight. The constants for the two lattice sums are independent
of both the moving mass and the initial radius. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


theorem scale_sum {x : ℝ} (he : 0 < ε) (h : |x| ≤ H/ε^2) :
    |(ε*ℓ)^2*x| ≤ H*ℓ^2 := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg (ε*ℓ)),mul_pow]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
    (by field_simp; ring)

theorem contract_bounds (h : InitialSeries φ ε ℓ Q d H) (hH : 0 < H)
    (hc : 32 ≤ C) (hC : 10*H ≤ C) (hr : C+2 ≤ t) (hs : Small t g ℓ) (he : 0 < ε)
    (hε : ε ≤ (t^2)⁻¹) (hℓ : (ℓ^2)⁻¹ ≤ 4*(t^2)⁻¹)
    (hm : |c-1| ≤ t*g^2/ε^2) :
    (contractions φ Q ε ℓ c).Bounds C t g ℓ d := by
  have ht := zero_lt_one.trans_le hs.unit
  have hl := zero_lt_one.trans_le hs.lower
  have h₀ : H ≤ C/8 := by linarith only [hC,hH]
  have h₁ : H ≤ t := by linarith only [hC,hH,hr]
  refine ⟨hc,hr,(scale_sum he h.I).trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)),
    (scale_sum he h.I').trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)),?_,?_,?_,
    zero_bound (by positivity)⟩
  · have hb : 1+Real.log ℓ ≤ t^2 := by linarith only [Real.log_le_sub_one_of_pos hl,hs.upper]
    exact h.B.trans ((mul_le_mul h₁ hb (by linarith only [Real.log_nonneg hs.lower]) ht.le).trans
      ((pow_succ' t 2).ge.trans (pow_le_pow_right₀ hs.unit (by decide : 3 ≤ 4))))
  · refine h.B'.trans ?_
    rw [one_div]
    refine (mul_le_mul_of_nonneg_left (add_le_add hℓ hε) hH.le).trans ?_
    rw [show H*(4*(t^2)⁻¹+(t^2)⁻¹) = 5*H*(t^2)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)
  refine (scale_sum (ℓ := ℓ) he hm).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hs.upper 2)
    (by positivity : 0 ≤ t*g^2)).trans_eq (by ring)

end Critical.Tangent.Origin
