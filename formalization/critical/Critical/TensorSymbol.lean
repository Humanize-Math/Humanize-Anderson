import Critical.TensorBase
import FixedMass.PhysicalInverseCompact

/-!
# Elliptic Fourier symbols on the common physical domain

The ratio to the unit massive energy differs from one by at most
one half. Thus the principal operator is a bounded multiplier after
the unit free generator. Its Green operator has the opposite order,
with the reciprocal multiplier followed by the compact bare inverse.
No additional domain is required for either identity.
-/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable (ω : Grid 4 → ℝ) (h : ∀ k, |ω k / massiveFrequency 1 k - 1| ≤ 1/2)

namespace Symbol

include h in
theorem ratio_lower (k : Grid 4) : 1/2 ≤ ω k / massiveFrequency 1 k := by
  linarith only [(abs_le.mp (h k)).1]

include h in
theorem lower (k : Grid 4) : 1/2 ≤ ω k := by
  have he := (le_div_iff₀ (massiveFrequency_pos zero_lt_one k)).mp (ratio_lower ω h k)
  linarith only [he,massiveFrequency_ge 1 k]

include h in
theorem ratio_pos (k : Grid 4) : 0 < ω k / massiveFrequency 1 k :=
  lt_of_lt_of_le (by norm_num) (ratio_lower ω h k)

include h in
private theorem delta_bound (k : Grid 4) :
    ‖((ω k / massiveFrequency 1 k - 1:ℝ):ℂ)‖ ≤ 1/2 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact h k

include h in
private theorem inverse_bound (k : Grid 4) :
    ‖((ω k / massiveFrequency 1 k:ℝ):ℂ)⁻¹‖ ≤ 2 := by
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (ratio_pos ω h k).le]
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) (ratio_lower ω h k)).trans_eq (by norm_num)

private def delta : Operator :=
  torusFourierMultiplier _ (by norm_num : (0:ℝ) ≤ 1/2) (delta_bound ω h)

private def ratio : Operator := 1 + delta ω h

private def reciprocal : Operator :=
  torusFourierMultiplier _ (by norm_num : (0:ℝ) ≤ 2) (inverse_bound ω h)

private theorem ratio_repr (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (ratio ω h u) k =
      ((ω k / massiveFrequency 1 k:ℝ):ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [ratio,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    map_add,lp.coeFn_add,Pi.add_apply,delta,torusFourierMultiplier_repr,
    Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
  abel

private theorem right (u : UnitTorusL2) : ratio ω h (reciprocal ω h u) = u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ratio_repr,reciprocal,torusFourierMultiplier_repr,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (ratio_pos ω h k).ne')]

private theorem left (u : UnitTorusL2) : reciprocal ω h (ratio ω h u) = u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [reciprocal,torusFourierMultiplier_repr,ratio_repr,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (ratio_pos ω h k).ne')]

def D : Hamiltonian := (ratio ω h).toLinearMap.comp (bareDomainOperator 1)
def G : Operator := bareGreen 1 zero_lt_one * reciprocal ω h

theorem inverse : IsDomainInverse (D ω h) (G ω h) := by
  have hg := bareGreen_isDomainInverse 1 zero_lt_one
  refine ⟨fun u => hg.inDomain (reciprocal ω h u),?_,?_⟩
  · intro u
    exact (congrArg (ratio ω h) (hg.apply_inverse (reciprocal ω h u))).trans (right ω h u)
  · intro u
    exact (congrArg (bareGreen 1 zero_lt_one) (left ω h (bareDomainOperator 1 u))).trans
      (hg.inverse_apply u)

theorem compact : IsCompactOperator (G ω h) :=
  (isCompactOperator_bareGreen 1 zero_lt_one).comp_clm (reciprocal ω h)

theorem repr (u : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (D ω h u) k =
      (ω k:ℂ) * (torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k := by
  rw [D,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,ratio_repr,bareDomainOperator_repr,
    ← mul_assoc,← Complex.ofReal_mul,div_mul_cancel₀ _ (massiveFrequency_pos zero_lt_one k).ne']

theorem near (u : UnitTorusDomain) :
    ‖D ω h u - torusFreeGenerator 1 u‖ ≤ ‖torusFreeGenerator 1 u‖/2 := by
  have he : bareDomainOperator 1 = torusFreeGenerator 1 := by simp [bareDomainOperator]
  have hb : ‖delta ω h‖ ≤ 1/2 := torusFourierMultiplier_norm_le _ _ _
  rw [D,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,ratio,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,he,add_sub_cancel_left]
  refine ((delta ω h).le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)

theorem symm (u v : UnitTorusDomain) :
    ⟪D ω h u,(v : UnitTorusL2)⟫_ℂ = ⟪(u : UnitTorusL2),D ω h v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (D ω h u),← e.inner_map_map (u : UnitTorusL2),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (D ω h u) k,e (v : UnitTorusL2) k⟫_ℂ =
    ⟪e (u : UnitTorusL2) k,e (D ω h v) k⟫_ℂ
  simp only [e,repr,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem coercive (u : UnitTorusDomain) :
    ‖(u : UnitTorusL2)‖^2 ≤ 2*(⟪D ω h u,(u : UnitTorusL2)⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  let x := e (u : UnitTorusL2)
  let y := e (D ω h u)
  have he : ‖(u : UnitTorusL2)‖^2 = (⟪x,x⟫_ℂ).re :=
    (congrArg (fun r : ℝ => r^2) (e.norm_map (u : UnitTorusL2)).symm).trans
      (norm_sq_eq_re_inner (𝕜 := ℂ) x)
  rw [he,← e.inner_map_map (D ω h u)]
  have hs : HasSum (fun k : Grid 4 => ⟪x k,x k⟫_ℂ) ⟪x,x⟫_ℂ := lp.hasSum_inner _ _
  have ht : HasSum (fun k : Grid 4 => ⟪y k,x k⟫_ℂ) ⟪y,x⟫_ℂ := lp.hasSum_inner _ _
  refine hasSum_le (fun k => ?_) (hs.mapL Complex.reCLM) ((ht.mapL Complex.reCLM).mul_left 2)
  change (⟪x k,x k⟫_ℂ).re ≤ 2*(⟪y k,x k⟫_ℂ).re
  rw [show y k = (ω k:ℂ) • x k from repr ω h u k,inner_smul_left,
    Complex.conj_ofReal,Complex.re_ofReal_mul,← mul_assoc]
  rw [show (⟪x k,x k⟫_ℂ).re = ‖x k‖^2 from
    (norm_sq_eq_re_inner (𝕜 := ℂ) (x k)).symm]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [lower ω h k])

end Symbol

def symbolKinetic : Kinetic where
  D := Symbol.D ω h
  G := Symbol.G ω h
  inv := Symbol.inverse ω h
  compact := Symbol.compact ω h
  lower := Symbol.coercive ω h
  near := Symbol.near ω h
  symm := Symbol.symm ω h

theorem symbolKinetic_repr (u : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr ((symbolKinetic ω h).D u) k =
      (ω k:ℂ) * (torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k :=
  Symbol.repr ω h u k

theorem symbolGreen_repr (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr ((symbolKinetic ω h).G f) k =
      (ω k:ℂ)⁻¹ * (torusOperatorFourierBasis 1).repr f k := by
  have hω : 0 < ω k := lt_of_lt_of_le (by norm_num) (Symbol.lower ω h k)
  have hi := (symbolKinetic ω h).inv
  have he := symbolKinetic_repr ω h ⟨_,hi.inDomain f⟩ k
  rw [hi.apply_inverse] at he
  rw [he,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hω.ne')]

end Critical.Modes

