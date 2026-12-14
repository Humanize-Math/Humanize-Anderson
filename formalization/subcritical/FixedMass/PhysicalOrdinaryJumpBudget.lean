import FixedMass.PhysicalCouplingLogRates

/-! The inverse-power errors remain small uniformly over every
truncation of the geometric screening schedule. -/

open Filter Function Set
open scoped Topology

noncomputable section
namespace FixedMass

theorem eventually_physicalOrdinary_jump_budget {strength A D : ℝ} (hStrength : 0 < strength)
    (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∀ᶠ ε in cutoffFilter, ∀ n : ℕ, (n:ℝ) ≤ A*logCutoff ε →
      let L := logCutoff ε
      let g := coupling strength ε
      (n:ℝ)*D*L⁻¹^6 ≤ g^5 ∧ (n:ℝ)*D*L⁻¹^6 ≤ (A*D)*L^(-3:ℝ) := by
  have hg := (coupling_tendsto_real_cutoff_zero strength).eventually_le_const (by norm_num : (0:ℝ) < 1)
  let R := max 1 (A*D/(strength^6))
  have hR : 1 ≤ R := le_max_left _ _
  filter_upwards [tendsto_logCutoff_atTop.eventually_ge_atTop R,hg] with ε hL hg₁
  intro n hn L g
  have hL₁ : 1 ≤ L := hR.trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hg₀ : 0 ≤ g := div_nonneg hStrength.le (Real.sqrt_nonneg _)
  have hg₆ : g^6 = strength^6*L^(-3:ℝ) := by
    change (coupling strength ε)^6 = _
    rw [coupling_eq_logCutoff_rpow hL₀.le,mul_pow,← Real.rpow_mul_natCast hL₀.le]
    congr 2
    norm_num
  have hInv : (L⁻¹)^2 ≤ L⁻¹ := by
    rw [pow_two]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hL₀.le) (inv_le_one_of_one_le₀ hL₁)
  have hSmall : A*D*L⁻¹ ≤ strength^6 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hL₀, mul_comm (strength^6)]
    exact (div_le_iff₀ (pow_pos hStrength _)).mp ((le_max_right _ _).trans hL)
  have hJ : (n:ℝ)*D*L⁻¹^6 ≤ (A*D)*L⁻¹^5 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hD)
      (pow_nonneg (inv_nonneg.mpr hL₀.le) _)).trans_eq ?_
    field_simp [hL₀.ne']
    <;> ring
  have hRpow : L^(-3:ℝ) = L⁻¹^3 := by
    rw [show (-3:ℝ) = -(3:ℕ) by norm_num,Real.rpow_neg hL₀.le,Real.rpow_natCast,inv_pow]
  have hJ' : (n:ℝ)*D*L⁻¹^6 ≤ (A*D)*(L⁻¹)^2*L⁻¹^3 := hJ.trans_eq (by ring)
  refine ⟨?_,?_⟩
  · have hs : (A*D)*L⁻¹^2 ≤ strength^6 :=
      (mul_le_mul_of_nonneg_left hInv (mul_nonneg hA hD)).trans hSmall
    exact ((hJ'.trans (mul_le_mul_of_nonneg_right hs (pow_nonneg (inv_nonneg.mpr hL₀.le) _))).trans_eq
      (by rw [← hRpow,← hg₆])).trans (pow_le_pow_of_le_one hg₀ hg₁ (by decide : 5 ≤ 6))
  · have hs : (A*D)*L⁻¹^2 ≤ A*D :=
      mul_le_of_le_one_right (mul_nonneg hA hD) (pow_le_one₀ (inv_nonneg.mpr hL₀.le) (inv_le_one_of_one_le₀ hL₁))
    exact (hJ'.trans (mul_le_mul_of_nonneg_right hs (pow_nonneg (inv_nonneg.mpr hL₀.le) _))).trans_eq
      (by rw [hRpow])

end FixedMass
