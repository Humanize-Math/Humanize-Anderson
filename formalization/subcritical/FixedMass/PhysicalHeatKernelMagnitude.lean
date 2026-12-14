import FixedMass.PhysicalEffectiveDomainPairing
import FixedMass.PhysicalHeatDomainWeighted
import FixedMass.ScreeningPotentialComparison

/-! Uniform magnitudes for the two rescaled kernel fields. The bound
uses the screened gap and the free-domain probes at the current scale. -/

open PAM4D
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalHeatKernel_magnitude {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω), physicalScreeningGapAt m hm hr δ (U.operator ω) →
        ∀ x y : UnitTorus,
          let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
          let ht := mul_pos hα (sq_pos_of_pos hr)
          ‖physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (x,y)‖ ≤ C * r⁻¹ ^ 6 ∧
          ‖physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)) (x,y)‖ ≤ C * r⁻¹ ^ 4 := by
  obtain ⟨_,_,κ,CorA,_,_,hκ,_,hCorA,hCorr,_⟩ :=
    exists_screened_potential_comparison_weighted_and_freeCorrection hm hδ
  obtain ⟨D,hD,hProbe⟩ := exists_regularizedHeatDifference_estimates hm hα hκ.le hCorA
  obtain ⟨A,hA,hHeat⟩ := exists_physicalHeatVector_norm_le_inverse
  let C₁ := δ⁻¹ * D ^ 2 + A / α * D
  let C₂ := (δ⁻¹ * D)^2
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := sq_nonneg _
  refine ⟨C₁ + C₂,add_nonneg hC₁ hC₂,?_⟩
  intro Ω _ r hr hr₁ hπ hTime U ω hGap x y K ht
  let t := α * r ^ 2
  let hτ := pow_pos hr 2
  let R := screenedInverse m (r ^ 2) hm hτ (U.operator ω)
  let G (w : UnitTorus) := regularizedFree m (r ^ 2) hm hτ (physicalHeatDomain ht w)
  have hInv := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ) (U.operator ω)
    (U.operator_inner_symmetric ω) hGap
  have hR : ‖R‖ ≤ δ⁻¹ * r ^ 2 := by
    have h := (screenedInverse_of_positive_gap hm hτ (div_pos hδ hτ) (U.operator ω)
      (U.operator_inner_symmetric ω) hGap).2
    rwa [inv_div, div_eq_inv_mul] at h
  have hG (w : UnitTorus) : ‖G w‖ ≤ D * r⁻¹ ^ 4 :=
    (hProbe hr hr₁ hTime (hCorr hr hr₁ hπ U ω hGap) w 0 le_rfl).2.2.1
  have hTx : ‖physicalHeatVector ht x‖ ≤ A / α * r⁻¹ ^ 2 := by
    refine (hHeat ht (by dsimp only [t] at *; linarith only [hTime, ht.le]) x).trans_eq ?_
    change A * (α * r ^ 2)⁻¹ = _
    rw [mul_inv, inv_pow, div_eq_mul_inv, mul_assoc]
  have hRG (w : UnitTorus) : ‖R (G w)‖ ≤ (δ⁻¹ * D) * r⁻¹ ^ 2 :=
    ((R.le_opNorm _).trans (mul_le_mul hR (hG w) (norm_nonneg _) (by positivity))).trans_eq (by
      field_simp [hr.ne',hδ.ne']
      ring)
  constructor
  · rw [show physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (x,y) =
        ⟪G x, R (G y)⟫_ℂ - ⟪physicalHeatVector ht x,G y⟫_ℂ from
      effectivePotential_inner_eq_regularizedFree_pair hm hτ hInv (physicalHeatDomain ht x) (physicalHeatDomain ht y)]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_inner_unitTorusOperator_le R _ _ hR (hG x) (hG y))
      ((norm_inner_le_norm _ _).trans (mul_le_mul hTx (hG y) (norm_nonneg _) (by positivity))))).trans ?_
    rw [show (δ⁻¹ * r ^ 2) * (D * r⁻¹ ^ 4) * (D * r⁻¹ ^ 4) + (A / α * r⁻¹ ^ 2) * (D * r⁻¹ ^ 4) =
      C₁ * r⁻¹ ^ 6 by dsimp only [C₁]; field_simp [hr.ne',hδ.ne',hα.ne']; ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) (by positivity)
  · rw [show physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)) (x,y) =
        ⟪R (G x),R (G y)⟫_ℂ from effectiveMarked_inner_eq_regularizedFree_pair hm hτ hInv
          (U.operator_inner_symmetric ω) (physicalHeatDomain ht x) (physicalHeatDomain ht y)]
    refine ((norm_inner_le_norm _ _).trans (mul_le_mul (hRG x) (hRG y) (norm_nonneg _) (by positivity))).trans ?_
    rw [show (δ⁻¹ * D * r⁻¹ ^ 2) * (δ⁻¹ * D * r⁻¹ ^ 2) = C₂ * r⁻¹ ^ 4 by dsimp only [C₂]; ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (by positivity)

end FixedMass
