import Critical.JointMeanEstimate
import FixedMass.RareOrdinaryLinearKernelBound

/-! At positive height the quadratic term only needs an unweighted
operator bound. Interpolate that estimate against the deterministic
exponential bound on the whole kernel. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point.High
open OffBall.Source

private theorem polynomial {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) :
    (1+d)^16*Real.exp (-b*d) ≤ loss b := by
  have hu : 1 + d ≤ (1+16/b)*Real.exp (b*d/16) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    have hj : 16/b*(b*d/16) = d := by field_simp; ring
    linarith only [hj,div_nonneg (by norm_num : (0:ℝ) ≤ 16) hb.le,mul_nonneg hb.le hd]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+d) hu 16
  rw [mul_pow,← Real.exp_nat_mul,show ((16:ℕ):ℝ)*(b*d/16) = b*d by push_cast; ring] at hp
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hp

private theorem interpolate {b d C A B X M : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hx : 0 ≤ X) (hm : 0 ≤ M)
    (hdet : X ≤ C * Real.exp (-b*d))
    (hlin : X ≤ A*Real.exp (-(b/2)*d)*M + B*M^2) :
    (1+d)^16*X ≤ loss (b/2)*(2*A+Real.sqrt (2*B*C))*M := by
  let e := Real.exp (-(b/2)*d)
  have he : 0 < e := Real.exp_pos _
  have hs : Real.exp (-b*d) = e^2 := by
    unfold e
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have h : X ≤ (2*A+Real.sqrt (2*B*C))*M*e := by
    rcases le_total X (2*A*e*M) with hi|hi
    · exact hi.trans ((le_of_eq (mul_right_comm _ _ _)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hm) he.le))
    · have hq : X ≤ 2*B*M^2 := by unfold e at hi; linarith only [hi,hlin]
      rw [hs] at hdet
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ 2*A)) hm) he.le)
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
      rw [sq X,mul_pow,mul_pow]
      exact (mul_le_mul hq hdet hx (hx.trans hq)).trans
        ((le_of_eq (by ring : 2*B*M^2*(C*e^2) = 2*B*C*M^2*e^2)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (show 2*B*C ≤ (Real.sqrt (2*B*C))^2 by
              rcases le_total 0 (2*B*C) with h|h
              · exact (Real.sq_sqrt h).symm.le
              · exact h.trans (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)))
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← mul_assoc,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (polynomial (half_pos hb) hd) (by positivity)).trans_eq
    (by ring)

variable {τ : ℝ} (hτ : 0 < τ) (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (h : EuclideanRealL2) (x y : Coordinates 4)

def Response (τ : ℝ) (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (h : EuclideanRealL2) (x y : Coordinates 4) (k : ℝ) : Prop :=
  ∃ f g : EuclideanRealL2,
    (⇑f =ᵐ[volume] fun z => euclideanHeat4 τ (x-z)*h z) ∧
    (⇑g =ᵐ[volume] fun z => euclideanHeat4 τ (y-z)*h z) ∧
    k = (∫ z, euclideanHeat4 τ (x-z)*h z*euclideanHeat4 τ (y-z)) + ⟪f,R g⟫_ℝ

include hτ in
private theorem l2 {f : EuclideanRealL2}
    (hf : ⇑f =ᵐ[volume] fun z => euclideanHeat4 τ (x-z)*h z) :
    ‖f‖ ≤ ((4*Real.pi*τ)^2)⁻¹ * ‖h‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf] with z hz
  rw [hz,norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (rareEuclideanHeat_bound hτ.le _) (norm_nonneg _)

include hτ in
theorem linear {C b D : ℝ} (hb : 0 < b) (hd : 0 ≤ D) :
    ∃ B > 0, ∀ R : EuclideanRealL2 →L[ℝ] EuclideanRealL2, ‖R‖ ≤ D →
      ∀ h x y k, Response τ R h x y k → |k| ≤ C*Real.exp (-b*dist x y) →
        (1+dist x y)^16*|k| ≤ B*‖h‖ := by
  let γ := b/2
  let V := ((4*Real.pi*τ)^2)⁻¹
  let A := (4*Real.exp (2*τ*γ^2))*(V*Real.exp (τ*γ^2))/(4*Real.pi*(2*τ))
  let B := D*V^2
  have hV : 0 ≤ V := by unfold V; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have h₀ := loss_nonneg γ
  refine ⟨loss γ*(2*A+Real.sqrt (2*B*C))+1, by positivity, ?_⟩
  rintro T ht f u v k ⟨p,q,hp,hq,hk⟩ hdet
  have he := abs_integral_euclideanHeat4_potential_pair_le (γ := γ) hτ u v f
  have hh : |⟪p,T q⟫_ℝ| ≤ B*‖f‖^2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm p _).trans ?_
    have hq' := (T.le_opNorm q).trans (mul_le_mul ht (l2 hτ f v hq) (norm_nonneg _) hd)
    exact (mul_le_mul (l2 hτ f u hp) hq' (norm_nonneg _) (by positivity)).trans_eq
      (by unfold B V; ring)
  refine (interpolate hb dist_nonneg hA (abs_nonneg k) (norm_nonneg f) hdet
    (B := B) ?_).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [hk]
  exact (abs_add_le _ _).trans (add_le_add he hh)

end Point.High
end Critical.Shield.Alarm

