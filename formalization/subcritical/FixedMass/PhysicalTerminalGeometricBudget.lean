import FixedMass.PhysicalCoupledGeometricPrefix
import FixedMass.ScaleBudget

/-! The retained large-deviation rate is evaluated at the actual radius
of each finite stage of the terminal shooting schedule. -/

open Set
open scoped FixedMass

noncomputable section
namespace FixedMass

def physicalTerminalGeometricRareRate (strength ν c a ε : ℝ) (j : ℕ) : ℝ :=
  ldBudget strength ν (scaleFraction ε c (screeningRadius (c*ε) a (j+1)))

theorem physicalTerminalGeometricRareRate_eq_stage
    {strength ν c a ε rFinal B δ : ℝ} (h₀ : 0 < c*ε) (ha : 1 < a)
    (i : Fin (screeningCount (c*ε) a rFinal)) :
    physicalTerminalGeometricRareRate strength ν c a ε i.val =
      ldBudget strength ν (scaleFraction ε c ((geometricScreeningSteps h₀ ha B δ) i).radius) := rfl

theorem physicalTerminalGeometricRareRate_ge {strength ν γ c a ε rFinal B δ : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε < 1) (ha : 1 < a)
    (hBudget : ∀ t ∈ Icc (0:ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t)
    (i : Fin (screeningCount (c*ε) a rFinal)) :
    γ ≤ physicalTerminalGeometricRareRate strength ν c a ε i.val := by
  have hr := geometricScreeningSteps_radius_lower (mul_pos hc hε) ha (B := B) (δ := δ) i
  have ht := scaleFraction_mem hε hε₁ hc hr
  rw [physicalTerminalGeometricRareRate_eq_stage (B := B) (δ := δ) (mul_pos hc hε) ha i]
  exact (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr ht.2))).trans
    (hBudget _ ht)

end FixedMass
