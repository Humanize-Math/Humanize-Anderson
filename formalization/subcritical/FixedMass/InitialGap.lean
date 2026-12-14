import FixedMass.EffectiveFlow
import FixedMass.PhysicalTruncation

/-! The initial positive gap of the concrete truncated operator in
v9, §2.1. This estimate is deterministic in the sample. -/

open PAM4D
open scoped ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem clampedPotential_abs_le {B ε : ℝ} (hB : 0 ≤ B)
    (strength : ℝ) (noise : C(UnitTorus, ℂ)) (x : UnitTorus) :
    ‖clampedPotential B strength ε noise x‖ ≤ B / ε ^ 2 := by
  have h : 0 ≤ B / ε ^ 2 := by positivity
  change ‖((max (-B / ε ^ 2) (min (B / ε ^ 2)
    (coupling strength ε * (noise x).re)) : ℝ) : ℂ)‖ ≤ B / ε ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le, neg_div]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

def initialEffectivePotential (B strength ε C : ℝ) (noise : C(UnitTorus, ℂ)) : UnitTorusOperator :=
  torusMultiplication (clampedPotential B strength ε noise -
    ContinuousMap.const UnitTorus (C : ℂ))

theorem initialEffectivePotential_norm_le {B ε : ℝ} (hB : 0 ≤ B)
    (strength C : ℝ) (noise : C(UnitTorus, ℂ)) :
    ‖initialEffectivePotential B strength ε C noise‖ ≤ B / ε ^ 2 + |C| := by
  apply (torusMultiplication_norm_le _).trans
  apply (ContinuousMap.norm_le _ (show 0 ≤ B / ε ^ 2 + |C| by positivity)).mpr
  intro x
  change ‖clampedPotential B strength ε noise x - (C : ℂ)‖ ≤ _
  exact (norm_sub_le _ _).trans
    (add_le_add (clampedPotential_abs_le hB strength noise x)
      (by rw [Complex.norm_real, Real.norm_eq_abs]))

private theorem initialEffectivePotential_scale_bound
    {B ε c C : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hLocal : B * c ^ 2 ≤ 1 / 8) (hCounterterm : |C| * (c * ε) ^ 2 ≤ 1 / 8)
    (strength : ℝ) (noise : C(UnitTorus, ℂ)) :
    ‖initialEffectivePotential B strength ε C noise‖ * (c * ε) ^ 2 ≤ 1 / 4 := by
  calc
    _ ≤ (B / ε ^ 2 + |C|) * (c * ε) ^ 2 :=
      mul_le_mul_of_nonneg_right (initialEffectivePotential_norm_le hB strength C noise) (sq_nonneg _)
    _ = B * c ^ 2 + |C| * (c * ε) ^ 2 := by field_simp; ring
    _ ≤ _ := by linarith

theorem microscopic_initial_gap {m B ε c C : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hCounterterm : |C| * (c * ε) ^ 2 ≤ 1 / 8)
    (strength : ℝ) (noise : C(UnitTorus, ℂ)) (f : UnitTorusDomain) :
    (3 / 4) * ((c * ε) ^ 2)⁻¹ * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m ((c * ε) ^ 2) hm
        (sq_pos_of_pos (mul_pos hc hε)) (initialEffectivePotential B strength ε C noise) f⟫_ℂ).re := by
  have hτ : 0 < (c * ε) ^ 2 := sq_pos_of_pos (mul_pos hc hε)
  have hSize := initialEffectivePotential_scale_bound hB hε hLocal hCounterterm strength noise
  apply screenedOperator_initial_gap hm hτ _ f
  rw [← div_eq_mul_inv, le_div_iff₀ hτ]
  exact hSize

theorem microscopic_initial_inverse {m B ε c C : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hCounterterm : |C| * (c * ε) ^ 2 ≤ 1 / 8)
    (strength : ℝ) (noise : C(UnitTorus, ℂ)) :
    let τ := (c * ε) ^ 2
    let hτ := sq_pos_of_pos (mul_pos hc hε)
    let U := initialEffectivePotential B strength ε C noise
    IsDomainInverse (screenedOperator m τ hm hτ U) (screenedInverse m τ hm hτ U) := by
  dsimp only
  apply screenedInverse_initial hm (sq_pos_of_pos (mul_pos hc hε))
  exact (initialEffectivePotential_scale_bound hB hε hLocal hCounterterm strength noise).trans_lt
    (by norm_num)

end FixedMass
