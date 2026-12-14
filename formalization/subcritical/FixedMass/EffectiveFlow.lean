import FixedMass.ScaleDifferentiation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NoncommRing

/-! Bounded representatives of the effective potential and marked
kernel of v9, §3.1. Between modifications the multiplication operator
`U = Y - C - ∑ U_b` stays fixed. -/

open PAM4D
open scoped InnerProductSpace

noncomputable section
namespace FixedMass

section Ring

variable {A : Type*} [Ring A]

/-- The two equivalent bounded representatives of the screened resolvent. -/
theorem screened_resolvent_algebra {K U B : A}
    (hl : (1 - U * K) * B = 1) (hr : B * (1 - U * K) = 1) :
    (1 - K * U) * (1 + K * B * U) = 1 ∧
      (1 + K * B * U) * (1 - K * U) = 1 ∧
      K * B = K + K * (B * U) * K ∧
      B * U = U + U * (K * B) * U := by
  have hl' : B = 1 + U * K * B := by
    rw [← hl]
    noncomm_ring
  have hr' : B = 1 + B * U * K := by
    rw [← hr]
    noncomm_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = 1 - K * U + K * ((1 - U * K) * B) * U := by noncomm_ring
      _ = 1 := by rw [hl, mul_one, sub_add_cancel]
  · calc
      _ = 1 - K * U + K * (B * (1 - U * K)) * U := by noncomm_ring
      _ = 1 := by rw [hr, mul_one, sub_add_cancel]
  · calc
      K * B = K * (1 + B * U * K) := congrArg (K * ·) hr'
      _ = _ := by noncomm_ring
  · calc
      B * U = (1 + U * K * B) * U := congrArg (· * U) hl'
      _ = _ := by noncomm_ring

/-- Bounded effective potential, defined from the free cutoff Green operator. -/
def effectivePotential (K U : A) : A := Ring.inverse (1 - U * K) * U

/-- The bounded marked kernel built from the effective potential. -/
def effectiveMarked (K U : A) : A :=
  (1 + effectivePotential K U * K) * (1 + K * effectivePotential K U)

/-- Exact change of the effective potential under a change in the free
cutoff, with the multiplication operator fixed. -/
theorem effectivePotential_sub_of_cutoff_change {K₀ K₁ U : A}
    (h₀ : IsUnit (1 - U * K₀)) (h₁ : IsUnit (1 - U * K₁)) :
    effectivePotential K₁ U - effectivePotential K₀ U =
      effectivePotential K₀ U * (K₁ - K₀) * effectivePotential K₁ U := by
  let F₀ := 1 - U * K₀
  let F₁ := 1 - U * K₁
  let B₀ := Ring.inverse F₀
  let B₁ := Ring.inverse F₁
  have hl : B₀ * F₀ = 1 := Ring.inverse_mul_cancel _ h₀
  have hr : F₁ * B₁ = 1 := Ring.mul_inverse_cancel _ h₁
  have h : B₁ - B₀ = B₀ * (F₀ - F₁) * B₁ := by
    calc
      _ = (B₀ * F₀) * B₁ - B₀ * (F₁ * B₁) := by rw [hl,hr,one_mul,mul_one]
      _ = _ := by noncomm_ring
  change B₁ * U - B₀ * U = (B₀ * U) * (K₁ - K₀) * (B₁ * U)
  rw [← sub_mul,h]
  dsimp only [F₀,F₁]
  noncomm_ring

end Ring

section Differentiation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [HasSummableGeomSeries A]

theorem effective_potential_derivative {K : ℝ → A} {U K' : A} {s : ℝ}
    (hK : HasDerivAt K K' s) (hInv : IsUnit (1 - U * K s)) :
    HasDerivAt (fun t ↦ effectivePotential (K t) U)
      (effectivePotential (K s) U * K' * effectivePotential (K s) U) s := by
  obtain ⟨b, hb⟩ := hInv
  have hInside : HasDerivAt (fun t ↦ 1 - U * K t) (-(U * K')) s := by
    simpa only [zero_sub] using (hasDerivAt_const s (1 : A)).sub (hK.const_mul U)
  have hInverse := hasFDerivAt_ringInverse (𝕜 := ℝ) b
  rw [hb] at hInverse
  have hProduct := (hInverse.comp_hasDerivAt s hInside).mul_const U
  have hRewrite : Ring.inverse (1 - U * K s) = (↑b⁻¹ : A) := by
    rw [← hb, Ring.inverse_unit]
  simpa only [effectivePotential, hRewrite, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, mul_neg, neg_mul, neg_neg, mul_assoc]
    using hProduct

/-- The two equations for the fields `V` and `J` follow by ordinary
differentiation in the bounded operator algebra. -/
theorem effective_marked_derivative {K : ℝ → A} {U K' : A} {s : ℝ}
    (hK : HasDerivAt K K' s) (hInv : IsUnit (1 - U * K s)) :
    HasDerivAt (fun t ↦ effectiveMarked (K t) U)
      (effectiveMarked (K s) U * K' * effectivePotential (K s) U +
        effectivePotential (K s) U * K' * effectiveMarked (K s) U) s := by
  have hV := effective_potential_derivative hK hInv
  have ha := (hasDerivAt_const s (1 : A)).add (hV.mul hK)
  have hb := (hasDerivAt_const s (1 : A)).add (hK.mul hV)
  convert ha.mul hb using 1
  simp only [effectiveMarked, zero_add]
  noncomm_ring

end Differentiation

section Physical

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The modified operator with potential represented as `D+L_r-U`. -/
def screenedOperator (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator) :
    UnitTorusDomain →ₗ[ℂ] UnitTorusL2 :=
  regularizedFree m τ hm hτ - U.toLinearMap.comp UnitTorusDomain.subtype

def screenedInverse (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator) :
    UnitTorusOperator :=
  cutoffGreen m τ hm hτ * Ring.inverse (1 - U * cutoffGreen m τ hm hτ)

/-- Lift the bounded Fredholm factorization to the common unbounded
operator domain. -/
theorem screenedInverse_isDomainInverse {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) :
    IsDomainInverse (screenedOperator m τ hm hτ U) (screenedInverse m τ hm hτ U) := by
  let K := cutoffGreen m τ hm hτ
  let Q := regularizedFree m τ hm hτ
  let A := screenedOperator m τ hm hτ U
  let B := Ring.inverse (1 - U * K)
  have hFree : IsDomainInverse Q K := cutoffGreen_isDomainInverse hm hτ
  have hLeft : (1 - U * K) * B = 1 := Ring.mul_inverse_cancel _ hInv
  have hRight : B * (1 - U * K) = 1 := Ring.inverse_mul_cancel _ hInv
  have hD (f : UnitTorusL2) : (K * B) f ∈ UnitTorusDomain := hFree.inDomain (B f)
  change IsDomainInverse A (K * B)
  refine ⟨hD, ?_, ?_⟩
  · intro f
    have h := DFunLike.congr_fun hLeft f
    change (B f - U (K (B f))) = f at h
    change Q ⟨K (B f), hFree.inDomain (B f)⟩ - U (K (B f)) = f
    rw [hFree.apply_inverse, h]
  · intro f
    have h := DFunLike.congr_fun hRight (Q f)
    change B (Q f - U (K (Q f))) = Q f at h
    rw [hFree.inverse_apply] at h
    change K (B (Q f - U (f : UnitTorusL2))) = f
    rw [h, hFree.inverse_apply]

/-- At the microscopic starting time a bounded perturbation of norm
strictly below `τ⁻¹` gives a well-defined inverse. -/
theorem screenedInverse_initial {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hSize : ‖U‖ * τ < 1) :
    IsDomainInverse (screenedOperator m τ hm hτ U) (screenedInverse m τ hm hτ U) := by
  apply screenedInverse_isDomainInverse hm hτ
  apply isUnit_one_sub_of_norm_lt_one
  calc
    ‖U * cutoffGreen m τ hm hτ‖ ≤ ‖U‖ * ‖cutoffGreen m τ hm hτ‖ := norm_mul_le _ _
    _ ≤ ‖U‖ * τ := mul_le_mul_of_nonneg_left (cutoffGreen_norm_le hm hτ) (norm_nonneg _)
    _ < 1 := hSize

theorem screenedInverse_eq_cutoff_add_effective {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) :
    screenedInverse m τ hm hτ U = cutoffGreen m τ hm hτ +
      cutoffGreen m τ hm hτ * effectivePotential (cutoffGreen m τ hm hτ) U * cutoffGreen m τ hm hτ :=
  (screened_resolvent_algebra (Ring.mul_inverse_cancel _ hInv) (Ring.inverse_mul_cancel _ hInv)).2.2.1

theorem screenedOperator_re_inner_ge {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (f : UnitTorusDomain) :
    (τ⁻¹ - ‖U‖) * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m τ hm hτ U f⟫_ℂ).re := by
  have hFree := regularizedFree_re_inner_ge hm hτ f
  have hPert :
      (⟪(f : UnitTorusL2), U (f : UnitTorusL2)⟫_ℂ).re ≤ ‖U‖ * ‖(f : UnitTorusL2)‖ ^ 2 := by
    calc
      (⟪(f : UnitTorusL2), U (f : UnitTorusL2)⟫_ℂ).re ≤
          ‖(f : UnitTorusL2)‖ * ‖U (f : UnitTorusL2)‖ :=
        re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖(f : UnitTorusL2)‖ * (‖U‖ * ‖(f : UnitTorusL2)‖) :=
        mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg _)
      _ = ‖U‖ * ‖(f : UnitTorusL2)‖ ^ 2 := by ring
  change _ ≤ (⟪(f : UnitTorusL2),
    regularizedFree m τ hm hτ f - U (f : UnitTorusL2)⟫_ℂ).re
  rw [inner_sub_right, Complex.sub_re, sub_mul]
  exact sub_le_sub hFree hPert

/-- Quantitative lower form bound at the initial scale. -/
theorem screenedOperator_initial_gap {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hU : ‖U‖ ≤ (1 / 4) * τ⁻¹) (f : UnitTorusDomain) :
    ((3 / 4) * τ⁻¹) * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m τ hm hτ U f⟫_ℂ).re :=
  (mul_le_mul_of_nonneg_right (by linarith only [hU]) (sq_nonneg _)).trans
    (screenedOperator_re_inner_ge hm hτ U f)

theorem effective_potential_cutoff_derivative {m s : ℝ} (hm : 0 < m) (hs : 0 < s)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m s hm hs)) :
    HasDerivAt (fun t ↦ effectivePotential (cutoffGreenPath m hm t) U)
      (effectivePotential (cutoffGreen m s hm hs) U * massiveHeat m s hs *
        effectivePotential (cutoffGreen m s hm hs) U) s := by
  have hU : IsUnit (1 - U * cutoffGreenPath m hm s) := by
    rw [cutoffGreenPath_of_pos hm hs]
    exact hInv
  simpa only [cutoffGreenPath_of_pos hm hs] using
    effective_potential_derivative (hasDerivAt_cutoffGreenPath hm hs) hU

theorem effective_marked_cutoff_derivative {m s : ℝ} (hm : 0 < m) (hs : 0 < s)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m s hm hs)) :
    HasDerivAt (fun t ↦ effectiveMarked (cutoffGreenPath m hm t) U)
      (effectiveMarked (cutoffGreen m s hm hs) U * massiveHeat m s hs *
        effectivePotential (cutoffGreen m s hm hs) U +
        effectivePotential (cutoffGreen m s hm hs) U * massiveHeat m s hs *
          effectiveMarked (cutoffGreen m s hm hs) U) s := by
  have hU : IsUnit (1 - U * cutoffGreenPath m hm s) := by
    rw [cutoffGreenPath_of_pos hm hs]
    exact hInv
  simpa only [cutoffGreenPath_of_pos hm hs] using
    effective_marked_derivative (hasDerivAt_cutoffGreenPath hm hs) hU

end Physical

end FixedMass
