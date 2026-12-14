import FixedMass.LogScaleFlow
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The run-time marked operator is the squared form of the solution
map in v9, §3.1. -/

open PAM4D
open scoped InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem domainInverse_inner_symmetric
    {Q : UnitTorusDomain →ₗ[ℂ] UnitTorusL2} {R : UnitTorusOperator}
    (hR : IsDomainInverse Q R)
    (hQ : ∀ f g : UnitTorusDomain, ⟪Q f, (g : UnitTorusL2)⟫_ℂ = ⟪(f : UnitTorusL2), Q g⟫_ℂ)
    (f g : UnitTorusL2) :
    ⟪R f, g⟫_ℂ = ⟪f, R g⟫_ℂ := by
  have h := hQ ⟨R f, hR.inDomain f⟩ ⟨R g, hR.inDomain g⟩
  rw [hR.apply_inverse f, hR.apply_inverse g] at h
  exact h.symm

theorem regularizedFree_inner_symmetric {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (f g : UnitTorusDomain) :
    ⟪regularizedFree m τ hm hτ f, (g : UnitTorusL2)⟫_ℂ =
      ⟪(f : UnitTorusL2), regularizedFree m τ hm hτ g⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (regularizedFree m τ hm hτ f) (g : UnitTorusL2),
    ← e.inner_map_map (f : UnitTorusL2) (regularizedFree m τ hm hτ g), lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  change ⟪e (regularizedFree m τ hm hτ f) k, e (g : UnitTorusL2) k⟫_ℂ =
    ⟪e (f : UnitTorusL2) k, e (regularizedFree m τ hm hτ g) k⟫_ℂ
  rw [regularizedFree_repr hm hτ, regularizedFree_repr hm hτ]
  simp only [e, RCLike.inner_apply, map_mul, map_add, Complex.conj_ofReal]
  ring

theorem screenedOperator_inner_symmetric {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (hU : ∀ f g, ⟪U f, g⟫_ℂ = ⟪f, U g⟫_ℂ)
    (f g : UnitTorusDomain) :
    ⟪screenedOperator m τ hm hτ U f, (g : UnitTorusL2)⟫_ℂ =
      ⟪(f : UnitTorusL2), screenedOperator m τ hm hτ U g⟫_ℂ := by
  change ⟪regularizedFree m τ hm hτ f - U (f : UnitTorusL2), (g : UnitTorusL2)⟫_ℂ =
    ⟪(f : UnitTorusL2), regularizedFree m τ hm hτ g - U (g : UnitTorusL2)⟫_ℂ
  rw [inner_sub_left, inner_sub_right, regularizedFree_inner_symmetric hm hτ, hU]

theorem effectivePotential_inner_symmetric {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ f g, ⟪U f, g⟫_ℂ = ⟪f, U g⟫_ℂ) (f g : UnitTorusL2) :
    ⟪effectivePotential (cutoffGreen m τ hm hτ) U f, g⟫_ℂ =
      ⟪f, effectivePotential (cutoffGreen m τ hm hτ) U g⟫_ℂ := by
  let R := screenedInverse m τ hm hτ U
  have hR := domainInverse_inner_symmetric (screenedInverse_isDomainInverse hm hτ hInv)
    (screenedOperator_inner_symmetric hm hτ U hU)
  rw [(effective_fields_eq_of_screenedInverse hm hτ hInv).1]
  change ⟪U f + U (R (U f)), g⟫_ℂ = ⟪f, U g + U (R (U g))⟫_ℂ
  rw [inner_add_left, inner_add_right, hU f g, hU (R (U f)) g, hR, hU f (R (U g))]

theorem effectiveMarked_inner_eq_solution_inner {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ f g, ⟪U f, g⟫_ℂ = ⟪f, U g⟫_ℂ) (f g : UnitTorusL2) :
    let R := screenedInverse m τ hm hτ U
    let W := (1 + R * U : UnitTorusOperator)
    ⟪f, effectiveMarked (cutoffGreen m τ hm hτ) U g⟫_ℂ = ⟪W f, W g⟫_ℂ := by
  let R := screenedInverse m τ hm hτ U
  let W := (1 + R * U : UnitTorusOperator)
  have hAdj : ∀ x y, ⟪W x, y⟫_ℂ = ⟪x, (1 + U * R : UnitTorusOperator) y⟫_ℂ := by
    intro x y
    change ⟪x + R (U x), y⟫_ℂ = ⟪x, y + U (R y)⟫_ℂ
    rw [inner_add_left, inner_add_right, domainInverse_inner_symmetric
      (screenedInverse_isDomainInverse hm hτ hInv) (screenedOperator_inner_symmetric hm hτ U hU),
      hU]
  have hJ := (effective_fields_eq_of_screenedInverse hm hτ hInv).2
  change effectiveMarked (cutoffGreen m τ hm hτ) U = (1 + U * R) * W at hJ
  change ⟪f, effectiveMarked (cutoffGreen m τ hm hτ) U g⟫_ℂ = ⟪W f, W g⟫_ℂ
  rw [hJ]
  exact (hAdj f (W g)).symm

end FixedMass
