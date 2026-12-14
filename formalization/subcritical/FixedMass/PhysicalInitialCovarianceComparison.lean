import FixedMass.CumulantNearFarGain
import FixedMass.CumulantNormAlgebra

/-! A microscopic covariance comparison keeps the Gaussian coefficient
separate from the remainder and its logarithmic loss. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance physicalInitialCovarianceComparisonUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_initialCovarianceNorm_of_gaussian_comparison {γ : ℝ} (hγ : 0 < γ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ {r g A B M : ℝ}, 0 < r → 0 < g → g ≤ 1 → 0 ≤ A → 0 ≤ B → 0 ≤ M →
      ∀ (F G : (Fin 3 → UnitTorus) → ℂ), Measurable F → Measurable G →
      (∀ z, ‖F z‖ ≤ B/(r^6)^2 * Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r)))) →
      (∀ z, ‖G z‖ ≤ A*g^2/(r^6)^2 * Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r)))) →
      (∀ z, ‖F z-G z‖ ≤ M*g^3/(r^6)^2) →
      ordinaryCumulantNorm 2 r F ≤ C*A*g^2+D*(M+B+A)*(1-Real.log g)^20*g^3 := by
  obtain ⟨C,hC,hInt⟩ := exists_weighted_cumulant_crude_integral_le hγ 3
  obtain ⟨D,hD,hErr⟩ := exists_ordinaryCumulantNorm_le_of_near_far hγ 2 3 (by decide)
  refine ⟨C,D,hC,hD,?_⟩
  intro r g A B M hr hg hg₁ hA hB hM F G hF hG hFB hGB hNear
  let d (z : Fin 3 → UnitTorus) := uvVertexDiameter (Fin.cons 0 z)/r
  have hExp (z : Fin 3 → UnitTorus) : Real.exp (-(γ*d z)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ.le (div_nonneg (uvVertexDiameter_nonneg _) hr.le)))
  have hGnear (z : Fin 3 → UnitTorus) : ‖G z‖ ≤ A*g^2/(r^6)^2 :=
    (hGB z).trans (mul_le_of_le_one_right (by positivity) (hExp z))
  have hFI : Integrable F := (integrable_const (B/(r^6)^2)).mono' hF.aestronglyMeasurable
    (.of_forall fun z ↦ (hFB z).trans (mul_le_of_le_one_right (by positivity) (hExp z)))
  have hGI : Integrable G := (integrable_const (A*g^2/(r^6)^2)).mono' hG.aestronglyMeasurable
    (.of_forall hGnear)
  have hGauss := hInt hr (T := 0) le_rfl (show 0 ≤ A*g^2/(r^6)^2 by positivity)
    (show 0 ≤ A*g^2/(r^6)^2 by positivity) G hG hGnear hGB
  have hGauss' : ordinaryCumulantNorm 2 r G ≤ C*A*g^2 := by
    change r^(0:ℤ)*_ ≤ _
    rw [zpow_zero,one_mul]
    refine hGauss.trans_eq ?_
    norm_num
    field_simp [hr.ne']
    <;> ring
  have hFar (z : Fin 3 → UnitTorus) :
      ‖F z-G z‖ ≤ (B+A)/(r^6)^2*Real.exp (-(γ*d z)) := by
    have hG₁ : g^2 ≤ 1 := pow_le_one₀ hg.le hg₁
    have hB' := (hGB z).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hA hG₁) (by positivity)) (Real.exp_nonneg _))
    exact ((norm_sub_le _ _).trans (add_le_add (hFB z) hB')).trans_eq (by ring)
  have hh := hErr hr hg hg₁ hM (add_nonneg hB hA) (F-G) (hF.sub hG) hNear hFar
  norm_num only [Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd] at hh
  have h := scaledCumulantNorm_add_le hr (4-2*(2:ℤ)) hGI (hFI.sub hGI)
  have hSum : (fun z ↦ G z+(F-G) z) = F := by funext z; simp <;> ring
  rw [hSum] at h
  exact h.trans ((add_le_add hGauss' hh).trans_eq (by ring))

end FixedMass
