import FixedMass.MarkedKernelForm

/-! Effective and marked pairings on the common Fourier domain.
The identities move every potentially large multiplication operator
off the probes, leaving just the screened inverse. -/

open PAM4D
open scoped InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem norm_inner_unitTorusOperator_le (Q : UnitTorusOperator) (f g : UnitTorusL2)
    {N A B : ℝ} (hN : ‖Q‖ ≤ N) (hA : ‖f‖ ≤ A) (hB : ‖g‖ ≤ B) :
    ‖⟪f,Q g⟫_ℂ‖ ≤ N * A * B := by
  have hN₀ : 0 ≤ N := (norm_nonneg Q).trans hN
  have hA₀ : 0 ≤ A := (norm_nonneg f).trans hA
  refine (norm_inner_le_norm _ _).trans (((mul_le_mul_of_nonneg_left
    (Q.le_opNorm _) (norm_nonneg _)).trans (mul_le_mul hA
      (mul_le_mul hN hB (norm_nonneg _) hN₀) (by positivity) hA₀)).trans_eq ?_)
  ring

theorem screenedInverse_regularizedFree_apply {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (g : UnitTorusDomain) :
    let R := screenedInverse m τ hm hτ U
    R (regularizedFree m τ hm hτ g) = (g : UnitTorusL2) + R (U (g : UnitTorusL2)) := by
  intro R
  have h := (screenedInverse_isDomainInverse hm hτ hInv).inverse_apply g
  change R (regularizedFree m τ hm hτ g - U (g : UnitTorusL2)) = (g : UnitTorusL2) at h
  rw [map_sub] at h
  exact sub_eq_iff_eq_add.mp h

theorem effectivePotential_inner_eq_regularizedFree_pair {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) {U : UnitTorusOperator}
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) (f g : UnitTorusDomain) :
    let A := regularizedFree m τ hm hτ
    let R := screenedInverse m τ hm hτ U
    ⟪(f : UnitTorusL2), effectivePotential (cutoffGreen m τ hm hτ) U (g : UnitTorusL2)⟫_ℂ =
      ⟪A f, R (A g)⟫_ℂ - ⟪(f : UnitTorusL2), A g⟫_ℂ := by
  intro A R
  have hR := screenedInverse_isDomainInverse hm hτ hInv
  let g' : UnitTorusDomain := ⟨R (A g), hR.inDomain (A g)⟩
  have hApply := hR.apply_inverse (A g)
  change A g' - U (R (A g)) = A g at hApply
  have hValue : A g' = A g + effectivePotential (cutoffGreen m τ hm hτ) U (g : UnitTorusL2) := by
    rw [sub_eq_iff_eq_add.mp hApply, (effective_fields_eq_of_screenedInverse hm hτ hInv).1]
    rw [screenedInverse_regularizedFree_apply hm hτ hInv g, map_add]
    rfl
  change _ = ⟪A f, (g' : UnitTorusL2)⟫_ℂ - ⟪(f : UnitTorusL2), A g⟫_ℂ
  rw [regularizedFree_inner_symmetric hm hτ, hValue, inner_add_right, add_sub_cancel_left]

theorem effectivePotential_diff_inner_eq_screenedInverse_diff {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) {U V : UnitTorusOperator}
    (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hV : IsUnit (1 - V * cutoffGreen m τ hm hτ)) (f g : UnitTorusDomain) :
    let K := cutoffGreen m τ hm hτ
    let A := regularizedFree m τ hm hτ
    ⟪(f : UnitTorusL2), (effectivePotential K U - effectivePotential K V) (g : UnitTorusL2)⟫_ℂ =
      ⟪A f, (screenedInverse m τ hm hτ U - screenedInverse m τ hm hτ V) (A g)⟫_ℂ := by
  dsimp only
  simp only [ContinuousLinearMap.sub_apply, inner_sub_right,
    effectivePotential_inner_eq_regularizedFree_pair hm hτ hU,
    effectivePotential_inner_eq_regularizedFree_pair hm hτ hV, sub_sub_sub_cancel_right]

theorem effectiveMarked_inner_eq_regularizedFree_pair {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) {U : UnitTorusOperator}
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ f g, ⟪U f, g⟫_ℂ = ⟪f, U g⟫_ℂ) (f g : UnitTorusDomain) :
    let A := regularizedFree m τ hm hτ
    let R := screenedInverse m τ hm hτ U
    ⟪(f : UnitTorusL2), effectiveMarked (cutoffGreen m τ hm hτ) U (g : UnitTorusL2)⟫_ℂ =
      ⟪R (A f), R (A g)⟫_ℂ := by
  intro A R
  rw [effectiveMarked_inner_eq_solution_inner hm hτ hInv hU,
    screenedInverse_regularizedFree_apply hm hτ hInv f,
    screenedInverse_regularizedFree_apply hm hτ hInv g]
  rfl

end FixedMass
