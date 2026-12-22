import Critical.ShortFamily
import Critical.Readout

/-!
# Resolvent comparison and the quadratic expansion of a short test, §13

The reference and perturbed pairs both change scale. The two resolvent
identities are used separately. In the quadratic expansion the defect of
the equation for h is e = E h. We keep its two complex contributions
separate until taking real parts.
-/

noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D
open scoped InnerProductSpace FixedMass ComplexConjugate

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

/-- In the order of the manuscript, W and A are the perturbed inverses
at w and Mw, K and J are the corresponding free inverses. -/
theorem short_resolvent {𝓐 : Type*} [Ring 𝓐] {W A K J D U : 𝓐}
    (ha : A = W + A*D*W - A*U*W) (hj : J = K + K*D*J) :
    A - J = (1 + A*D)*(W-K)*(1 + D*J) - A*U*W*(1 + D*J) := by
  have h₁ : (1 + A*D)*W - A*U*W = A := by
    rw [add_mul,one_mul]
    exact ha.symm
  have h₂ : K*(1 + D*J) = J := by
    rw [mul_add,mul_one,← mul_assoc]
    exact hj.symm
  rw [mul_sub,sub_mul,sub_right_comm,← sub_mul,h₁,mul_assoc (1 + A*D) K,h₂,
    mul_add,mul_one,add_mul,one_mul,← mul_assoc A D J]
  abel

/-- The two perturbations on the common Fourier domain suffice. -/
theorem short_resolvent_domain
    {T₀ T₁ B₀ B₁ : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    {W A K J D U : UnitTorusOperator}
    (hW : IsDomainInverse T₀ W) (hA : IsDomainInverse T₁ A)
    (hK : IsDomainInverse B₀ K) (hJ : IsDomainInverse B₁ J)
    (ht : ∀ u, T₁ u = T₀ u - D (u:UnitTorusL2) + U (u:UnitTorusL2))
    (hb : ∀ u, B₀ u = B₁ u + D (u:UnitTorusL2)) :
    A - J = (1 + A*D)*(W-K)*(1 + D*J) - A*U*W*(1 + D*J) := by
  apply short_resolvent
  · have h := Readout.inverse_step (H := D - U) hA hW (by
      intro u
      rw [ht,ContinuousLinearMap.sub_apply]
      abel)
    rw [mul_sub,sub_mul] at h
    calc
      A = W + (A - W) := by abel
      _ = W + A*D*W - A*U*W := by rw [h]; abel
  · have h := Readout.inverse_step (H := -D) hK hJ (by
      intro u
      rw [hb,ContinuousLinearMap.neg_apply]
      abel)
    rw [mul_neg,neg_mul] at h
    calc
      J = K - (K - J) := by abel
      _ = K + K*D*J := by rw [h,sub_neg_eq_add]

/-- Passing from the defect equation for h to the inverse identity
does not require a separate bound on the unbounded operator. -/
theorem short_defect {T : UnitTorusDomain →ₗ[ℂ] UnitTorusL2} {R : UnitTorusOperator}
    (hR : IsDomainInverse T R) {h : UnitTorusDomain} {f q e : UnitTorusL2}
    (ht : T h = f - q + e) :
    R f = (h:UnitTorusL2) + R (q - e) := by
  have hi := hR.inverse_apply h
  rw [ht,map_add,map_sub] at hi
  rw [← hi,map_sub]
  abel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The three contributions in the smoothed resolvent estimate are
the change from Mw to d, the smoothed potential at w, and the intervening
corrections. The exterior factors X and Y absorb the removal of one
smoothing operator on each side. -/
theorem short_smooth_bound {R W A K J D U V T S X Y : E →L[ℂ] E}
    (ha : A = W + A*D*W - A*U*W) (hj : J = K + K*D*J)
    (hv : W - K = K*V*K)
    (hx : T.adjoint * (1 + A*D) * K = X*S)
    (hy : K * (1 + D*J) * T = S*Y) :
    ‖T.adjoint * (R-J) * T‖ ≤ ‖T.adjoint * (R-A) * T‖ +
      (‖X‖ * ‖S*V*S‖ * ‖Y‖ + ‖T.adjoint * (A*U*W*(1 + D*J)) * T‖) := by
  have hmid : T.adjoint * ((1 + A*D)*(K*V*K)*(1 + D*J)) * T = X*(S*V*S)*Y := by
    calc
      _ = (T.adjoint * (1 + A*D) * K) * V * (K * (1 + D*J) * T) := by
        simp only [mul_assoc]
      _ = _ := by rw [hx,hy]; simp only [mul_assoc]
  have sub : T.adjoint * (A-J) * T =
      X*(S*V*S)*Y - T.adjoint * (A*U*W*(1 + D*J)) * T := by
    rw [short_resolvent ha hj,hv,mul_sub,sub_mul,hmid]
  rw [← sub_add_sub_cancel R A J,mul_add,add_mul,sub]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  exact add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) le_rfl

/-- V and K' need not be self-adjoint for the expansion with real parts.
The three transpose identities used in the proof are stated explicitly. -/
structure Expansion (K P R V K' : E →L[ℂ] E) (f ψ h e : E) : Prop where
  symmK : K.adjoint = K
  symmP : P.adjoint = P
  symmR : R.adjoint = R
  free : K f = ψ - P ψ
  lift : h = ψ + K (V ψ)
  return_eq : R f = h + R (P (V ψ) - e)

namespace Expansion

variable {K P R V K' : E →L[ℂ] E} {f ψ h e : E}

private theorem transpose {A : E →L[ℂ] E} (hA : A.adjoint = A) (x y : E) :
    ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := by
  simpa only [hA] using ContinuousLinearMap.adjoint_inner_left A y x

/-- Exact complex expansion, including both occurrences of the defect. -/
theorem identity (d : Expansion K P R V K' f ψ h e) :
    ⟪f,R f⟫_ℂ = ⟪f,ψ⟫_ℂ + ⟪ψ,V ψ⟫_ℂ +
      ⟪V ψ,(K*P + P*K'*P) (V ψ)⟫_ℂ +
      ⟪P (V ψ),(R-K') (P (V ψ))⟫_ℂ - ⟪f,R e⟫_ℂ - ⟪R e,P (V ψ)⟫_ℂ := by
  have hh : ⟪f,h⟫_ℂ = ⟪f,ψ⟫_ℂ + (⟪ψ,V ψ⟫_ℂ - ⟪ψ,P (V ψ)⟫_ℂ) := by
    rw [d.lift,inner_add_right,← transpose d.symmK,d.free,inner_sub_left,transpose d.symmP]
  have hq : ⟪h,P (V ψ)⟫_ℂ = ⟪ψ,P (V ψ)⟫_ℂ + ⟪V ψ,K (P (V ψ))⟫_ℂ := by
    rw [d.lift,inner_add_left,transpose d.symmK]
  have hr : ⟪f,R (P (V ψ))⟫_ℂ = ⟪h,P (V ψ)⟫_ℂ +
      (⟪P (V ψ),R (P (V ψ))⟫_ℂ - ⟪R e,P (V ψ)⟫_ℂ) := by
    rw [← transpose d.symmR,d.return_eq,map_sub,inner_add_left,inner_sub_left,
      transpose d.symmR]
  rw [d.return_eq,map_sub,inner_add_right,inner_sub_right,hh,hr,hq]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,inner_sub_right]
  rw [← transpose d.symmP (V ψ) (K' (P (V ψ)))]
  abel

/-- The free term, X, and Q_M. -/
def main (K P V K' : E →L[ℂ] E) (f ψ : E) : ℝ :=
  (⟪f,ψ⟫_ℂ).re + (⟪ψ,V ψ⟫_ℂ).re + (⟪V ψ,(K*P + P*K'*P) (V ψ)⟫_ℂ).re

theorem real_identity (d : Expansion K P R V K' f ψ h e) :
    (⟪f,R f⟫_ℂ).re = main K P V K' f ψ +
      (⟪P (V ψ),(R-K') (P (V ψ))⟫_ℂ).re - (⟪f + P (V ψ),R e⟫_ℂ).re := by
  rw [d.identity,← inner_conj_symm (R e) (P (V ψ)),inner_add_left]
  simp only [main,Complex.add_re,Complex.sub_re,Complex.conj_re]
  abel

/-- Deterministic bound with the localized quadratic contribution left
intact for use with the smoothed resolvent estimate. -/
theorem bound (d : Expansion K P R V K' f ψ h e) :
    |(⟪f,R f⟫_ℂ).re - main K P V K' f ψ| ≤
      |(⟪P (V ψ),(R-K') (P (V ψ))⟫_ℂ).re| + ‖f + P (V ψ)‖ * (‖R‖ * ‖e‖) := by
  rw [d.real_identity,sub_right_comm,add_sub_cancel_left]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (R.le_opNorm e) (norm_nonneg _)))

theorem scaled (d : Expansion K P R V K' f ψ h e) {w : ℝ} {U : E →L[ℂ] E}
    (hr : R = (w⁻¹ ^ 2 : ℝ) • U) :
    |(⟪f,U f⟫_ℂ).re / w^2 - main K P V K' f ψ| ≤
      |(⟪P (V ψ),(R-K') (P (V ψ))⟫_ℂ).re| + ‖f + P (V ψ)‖ * (‖R‖ * ‖e‖) := by
  have hscale : (⟪f,R f⟫_ℂ).re = (⟪f,U f⟫_ℂ).re / w^2 := by
    rw [hr,ContinuousLinearMap.smul_apply,inner_smul_right_eq_smul,
      Complex.smul_re,smul_eq_mul,inv_pow,div_eq_mul_inv,mul_comm]
  rw [← hscale]
  exact d.bound

theorem test_bound {Z : Type*} [TopologicalSpace Z] {w C : ℝ} (a : Family Z w C) (p : Z)
    {K P R V K' U : UnitTorusOperator} {ψ h e : UnitTorusL2}
    (d : Expansion K P R V K' (a.f p) ψ h e) (hr : R = (w⁻¹ ^ 2 : ℝ) • U) :
    |(a.test p).val (kernel16 U) - main K P V K' (a.f p) ψ| ≤
      |(⟪P (V ψ),(R-K') (P (V ψ))⟫_ℂ).re| + ‖a.f p + P (V ψ)‖ * (‖R‖ * ‖e‖) := by
  rw [a.apply]
  exact d.scaled hr

/-- Construct the expansion from the defining identity for the effective
potential, W-K=KVK, the heat relation LK=P, and the change in the operator.
Here η denotes K⁻¹ψ. Only its image under the bounded maps is used. -/
theorem of_inverse {T₀ T₁ : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    {K P R V W L U : UnitTorusOperator} (K' : UnitTorusOperator)
    {f ψ η : UnitTorusL2}
    (hK : K.adjoint = K) (hP : P.adjoint = P) (hR : R.adjoint = R)
    (hW : IsDomainInverse T₀ W) (hi : IsDomainInverse T₁ R)
    (ht : ∀ u, T₁ u = T₀ u - L (u:UnitTorusL2) + U (u:UnitTorusL2))
    (hv : W - K = K*V*K) (hl : L*K = P) (hc : K*P = P*K)
    (hψ : K η = ψ) (hf : f = η - P η) :
    Expansion K P R V K' f ψ (W η) (U (W η)) := by
  have hv' : W η - K η = K (V (K η)) := DFunLike.congr_fun hv η
  have hl' (x : UnitTorusL2) : L (K x) = P x := DFunLike.congr_fun hl x
  have hlift : W η = ψ + K (V ψ) := by
    rw [hψ] at hv'
    exact sub_eq_iff_eq_add'.mp hv'
  refine ⟨hK,hP,hR,?_,hlift,?_⟩
  · have hc' : K (P η) = P (K η) := DFunLike.congr_fun hc η
    rw [hf,map_sub,hc',hψ]
  · apply short_defect hi (h := ⟨W η,hW.inDomain η⟩)
    rw [ht,hW.apply_inverse]
    change η - L (W η) + U (W η) = _
    have hL : L (W η) = P η + P (V ψ) := by
      rw [hlift,map_add,hl',← hψ,hl']
    rw [hL,hf,sub_add_eq_sub_sub]

omit [CompleteSpace E] in
private theorem pair_norm (A : E →L[ℂ] E) (x y : E) :
    |(⟪x,A y⟫_ℂ).re| ≤ ‖x‖ * (‖A‖ * ‖y‖) :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg _)))

/-- T is the truncated P S⁻¹ χ₁₀ and z the weighted input χ₁₀⁻¹ Z.
The second term measures the loss due to truncation. No inverse of S
on the full Hilbert space is needed. -/
theorem localized_pair (A T : E →L[ℂ] E) (q z : E) :
    |(⟪q,A q⟫_ℂ).re| ≤ ‖T.adjoint * A * T‖ * ‖z‖^2 +
      ‖A‖ * (‖q‖ + ‖T z‖) * ‖q - T z‖ := by
  have h₀ : |(⟪T z,A (T z)⟫_ℂ).re| ≤ ‖T.adjoint * A * T‖ * ‖z‖^2 := by
    have h := pair_norm (T.adjoint * A * T) z z
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right] at h
    exact h.trans_eq (by ring)
  have h₁ : (⟪q,A q⟫_ℂ).re = (⟪T z,A (T z)⟫_ℂ).re +
      ((⟪q - T z,A q⟫_ℂ).re + (⟪T z,A (q - T z)⟫_ℂ).re) := by
    rw [inner_sub_left,map_sub,inner_sub_right,Complex.sub_re,Complex.sub_re]
    abel
  rw [h₁]
  refine (abs_add_le _ _).trans (add_le_add h₀ ((abs_add_le _ _).trans ?_))
  exact (add_le_add (pair_norm _ _ _) (pair_norm _ _ _)).trans_eq (by ring)

theorem localized (d : Expansion K P R V K' f ψ h e) (T : E →L[ℂ] E) (z : E) :
    |(⟪f,R f⟫_ℂ).re - main K P V K' f ψ| ≤
      ‖T.adjoint * (R-K') * T‖ * ‖z‖^2 +
      ‖R-K'‖ * (‖P (V ψ)‖ + ‖T z‖) * ‖P (V ψ) - T z‖ +
      ‖f + P (V ψ)‖ * (‖R‖ * ‖e‖) :=
  d.bound.trans (add_le_add (localized_pair _ _ _ _) le_rfl)

end Expansion
end Critical.ShortTest

