import Critical.OriginStep

/-! Scaling bounds for the degree-six correction and its first
variation. All estimates are uniform over the allowed perturbations. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


namespace Step
variable {h τ U : ℝ} (p : Small t g ℓ)
include p

theorem scalar_step (hh : |h| ≤ 1) (ht : 0 < τ) (hC : C+2 ≤ t)
    (hc : |τ*(c-1)| ≤ t^5*g^2) (ha : |a| ≤ 2*C*(g*ℓ^2)^2) {k : ℝ} (hk : |k| ≤ τ) :
    Step h (-2*k*(c+h*a/τ-1)) (-2*k*(c-1)) (t^11*g^2) := by
  have hp := zero_lt_one.trans_le p.unit
  have hb : |(-2*k)*(c-1)| ≤ 2*t^5*g^2 := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [abs_mul,abs_of_pos ht] at hc
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk zero_le_two)
      (abs_nonneg _)).trans (by linarith only [hc])
  have hd : |a| ≤ 2*t^9*g^2 := by
    have hl := zero_lt_one.trans_le p.lower
    exact (ha.trans (mul_le_mul (by linarith only [hC] : 2*C ≤ 2*t)
      (pow_le_pow_left₀ (by have := p.positive; positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le p.upper 2) p.positive.le) 2)
      (sq_nonneg _) (by positivity))).trans_eq (by ring)
  have he : |-2*k*a/τ| ≤ 4*t^9*g^2 := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,abs_mul,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hk zero_le_two) hd
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show -2*k*(c+h*a/τ-1) = -2*k*(c-1)+h*(-2*k*a/τ) by ring]
  apply (affine hh hb he).enlarge
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hh' : 6*t^9 ≤ t^11 := by
    rw [show t^11 = t^2*t^9 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [p.big]) (by positivity)
  linarith only [hh',pow_le_pow_right₀ p.unit (by decide : 5 ≤ 9)]

theorem weights (hL : 0 < L) (hu : 0 ≤ U) (hv : U ≤ L^4*M)
    (hm : 1 ≤ M) (hM : 15*(2+M)*M^2 ≤ t) :
    let τ := (L⁻¹*ℓ)^2
    3*τ^2*U ≤ t^11 ∧ 15*(2+M)*(τ^2*U)^2 ≤ (t^11)^2 := by
  intro τ
  have hp := zero_lt_one.trans_le p.unit
  have hl := zero_lt_one.trans_le p.lower
  have hx := zero_lt_one.trans_le hm
  have ha : τ^2*U ≤ t^8*M := by
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
    rw [show τ^2*(L^4*M) = ℓ^4*M by unfold τ;field_simp;ring]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hl.le p.upper 4).trans_eq
      (pow_mul _ 2 4).symm) hx.le
  constructor
  · have hb : 3*M ≤ t := by
      have hh := mul_le_mul_of_nonneg_right (show 3 ≤ 15*(2+M) by linarith only [hm]) (sq_nonneg M)
      nlinarith only [hh,hM,hm]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 3)).trans
      ((by linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ t^8 by positivity)] :
        3*(t^8*M) ≤ t^9).trans (pow_le_pow_right₀ p.unit (by decide : 9 ≤ 11)))
  have hb := mul_le_mul_of_nonneg_right hM (show 0 ≤ t^16 by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hu) ha 2)
    (by positivity : 0 ≤ 15*(2+M))).trans ?_
  rw [← pow_mul]
  linarith only [hb,pow_le_pow_right₀ p.unit (by decide : 17 ≤ 11*2)]

theorem saving :
    136*(t^11)^2*g^6 ≤ t^2*(g*ℓ^2)^5/2 := by
  have hp := zero_lt_one.trans_le p.unit
  have hg := p.positive
  have he : 136*t^22 ≤ t^30 := by
    rw [show t^30 = t^8*t^22 by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [p.big,pow_le_pow_right₀ p.unit (by decide : 2 ≤ 8)]
  have hs : 136*(t^11)^2*g^6 ≤ g^5 := by
    have hw := (mul_le_mul_of_nonneg_left he hg.le).trans p.rate
    linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ g^5 by positivity)]
  have h₁ : g ≤ g*ℓ^2 := le_mul_of_one_le_right hg.le (one_le_pow₀ p.lower)
  refine hs.trans ((pow_le_pow_left₀ hg.le h₁ 5).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ t^2 by nlinarith only [p.big])
    (show 0 ≤ (g*ℓ^2)^5 by positivity)]

end Step

end Critical.Tangent.Origin
