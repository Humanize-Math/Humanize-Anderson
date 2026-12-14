import FixedMass.ScreeningGap
import FixedMass.PhysicalInverseSpectrum

/-! Bounded inverses throughout the screened evolution and their
exact change at a modification, v9, §§2–3. -/

open PAM4D Function
open scoped InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem cutoffGreen_inner_symmetric {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (f k : UnitTorusL2) :
    ⟪cutoffGreen m τ hm hτ f, k⟫_ℂ = ⟪f, cutoffGreen m τ hm hτ k⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (cutoffGreen m τ hm hτ f) k,
    ← e.inner_map_map f (cutoffGreen m τ hm hτ k),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  change ⟪e (cutoffGreen m τ hm hτ f) j, e k j⟫_ℂ =
    ⟪e f j, e (cutoffGreen m τ hm hτ k) j⟫_ℂ
  have hf := cutoffGreen_repr hm hτ f j
  have hk := cutoffGreen_repr hm hτ k j
  change e (cutoffGreen m τ hm hτ f) j = ((cutoffGreenSymbol τ (massiveFrequency m j) : ℝ) : ℂ) *
    e f j at hf
  change e (cutoffGreen m τ hm hτ k) j = ((cutoffGreenSymbol τ (massiveFrequency m j) : ℝ) : ℂ) *
    e k j at hk
  rw [hf, hk]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, mul_comm, mul_left_comm, mul_assoc]

theorem cutoffGreen_isCompactOperator {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    IsCompactOperator (cutoffGreen m τ hm hτ) := by
  rw [cutoffGreen_eq_bareGreen_comp]
  exact (isCompactOperator_bareGreen m hm).comp_clm _

private theorem screenedFactor_injective {m τ c : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hc : 0 < c) (U : UnitTorusOperator)
    (hGap : ∀ f : UnitTorusDomain, c * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m τ hm hτ U f⟫_ℂ).re) :
    Injective (1 - U * cutoffGreen m τ hm hτ : UnitTorusOperator) := by
  apply (injective_iff_map_eq_zero _).2
  intro f hf
  let K := cutoffGreen m τ hm hτ
  have hK := cutoffGreen_isDomainInverse hm hτ
  let v : UnitTorusDomain := ⟨K f, hK.inDomain f⟩
  have hV : screenedOperator m τ hm hτ U v = 0 := by
    change (regularizedFree m τ hm hτ v) - U (K f) = 0
    rw [show regularizedFree m τ hm hτ v = f from hK.apply_inverse f]
    exact hf
  have hLower := hGap v
  rw [hV, inner_zero_right, Complex.zero_re] at hLower
  have hZero : (v : UnitTorusL2) = 0 := by
    by_contra hn
    exact (not_lt_of_ge hLower) (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  rw [← hK.apply_inverse f]
  have hz : v = 0 := Subtype.ext hZero
  change regularizedFree m τ hm hτ v = 0
  rw [hz, map_zero]

theorem screenedFactor_isUnit_of_positive_gap {m τ c : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hc : 0 < c) (U : UnitTorusOperator)
    (hU : ∀ f k, ⟪U f, k⟫_ℂ = ⟪f, U k⟫_ℂ)
    (hGap : ∀ f : UnitTorusDomain, c * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m τ hm hτ U f⟫_ℂ).re) :
    IsUnit (1 - U * cutoffGreen m τ hm hτ) := by
  let K := cutoffGreen m τ hm hτ
  have hInj : Injective (1 + (-U) * K : UnitTorusOperator) := by
    rw [neg_mul, ← sub_eq_add_neg]
    exact screenedFactor_injective hm hτ hc U hGap
  have hSym : ∀ f k, ⟪(-U) f, k⟫_ℂ = ⟪f, (-U) k⟫_ℂ := by
    intro f k
    simp only [ContinuousLinearMap.neg_apply, inner_neg_left, inner_neg_right, hU]
  have h := isUnit_one_add_compactFactor K (-U) (-U)
    (cutoffGreen_isCompactOperator hm hτ) (cutoffGreen_inner_symmetric hm hτ) hSym hInj hInj
  simpa only [neg_mul, ← sub_eq_add_neg] using h

theorem screenedInverse_of_positive_gap {m τ c : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hc : 0 < c) (U : UnitTorusOperator)
    (hU : ∀ f k, ⟪U f, k⟫_ℂ = ⟪f, U k⟫_ℂ)
    (hGap : ∀ f : UnitTorusDomain, c * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m τ hm hτ U f⟫_ℂ).re) :
    IsDomainInverse (screenedOperator m τ hm hτ U) (screenedInverse m τ hm hτ U) ∧
      ‖screenedInverse m τ hm hτ U‖ ≤ c⁻¹ := by
  let R := screenedInverse m τ hm hτ U
  have hR := screenedInverse_isDomainInverse hm hτ
    (screenedFactor_isUnit_of_positive_gap hm hτ hc U hU hGap)
  refine ⟨hR, R.opNorm_le_bound (inv_nonneg.mpr hc.le) ?_⟩
  intro f
  let v : UnitTorusDomain := ⟨R f, hR.inDomain f⟩
  have hV : screenedOperator m τ hm hτ U v = f := hR.apply_inverse f
  have hLo := (hGap v).trans (re_inner_le_norm (𝕜 := ℂ) (v : UnitTorusL2) _)
  rw [hV] at hLo
  change c * ‖R f‖ ^ 2 ≤ ‖R f‖ * ‖f‖ at hLo
  by_cases hv : ‖R f‖ = 0
  · rw [hv]
    positivity
  have hpos := lt_of_le_of_ne (norm_nonneg (R f)) (Ne.symm hv)
  have h := le_of_mul_le_mul_left (show ‖R f‖ * (c * ‖R f‖) ≤ ‖R f‖ * ‖f‖ by
    convert hLo using 1
    ring) hpos
  rwa [← div_eq_inv_mul, le_div_iff₀' hc]

/-- The exact modification identity, on the common unbounded domain. -/
theorem domainInverse_sub_of_add {A A' : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    {R R' B : UnitTorusOperator} (hR : IsDomainInverse A R) (hR' : IsDomainInverse A' R')
    (hAdd : ∀ f : UnitTorusDomain, A' f = A f + B (f : UnitTorusL2)) :
    R' - R = -(R' * B * R) := by
  ext f : 1
  let u : UnitTorusDomain := ⟨R f, hR.inDomain f⟩
  have h := hR'.inverse_apply u
  rw [hAdd, map_add, show A u = f from hR.apply_inverse f] at h
  change R' f - R f = -(R' (B (R f)))
  change R' f + R' (B (R f)) = R f at h
  calc
    _ = R' f - (R' f + R' (B (R f))) := congrArg (R' f - ·) h.symm
    _ = _ := by abel

theorem screenedInverse_modification {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U B : UnitTorusOperator)
    (hR : IsDomainInverse (screenedOperator m τ hm hτ U) (screenedInverse m τ hm hτ U))
    (hR' : IsDomainInverse (screenedOperator m τ hm hτ (U - B))
      (screenedInverse m τ hm hτ (U - B))) :
    screenedInverse m τ hm hτ (U - B) - screenedInverse m τ hm hτ U =
      -(screenedInverse m τ hm hτ (U - B) * B * screenedInverse m τ hm hτ U) := by
  refine domainInverse_sub_of_add hR hR' (fun f ↦ ?_)
  change regularizedFree m τ hm hτ f - (U (f : UnitTorusL2) - B (f : UnitTorusL2)) =
    regularizedFree m τ hm hτ f - U (f : UnitTorusL2) + B (f : UnitTorusL2)
  abel

end FixedMass
