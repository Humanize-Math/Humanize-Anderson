import PAM4D.MixedDiagonalWeight
import PAM4D.HeatOrigin
import PAM4D.UVContinuousCoefficient

/-! The diagonal projection of a scalar translation-invariant mean,
with a quantitative bound expressed through its actual non-diagonal part. -/

open Filter Function MeasureTheory PAM4D Set

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem relativeMean_remove_diagonal_le {L r t : ℝ} [Fact (0 < L)] (hr : 0 < r) (ht : 0 < t)
    (p : ℕ) {F G : PAMTorus L → ℂ} (hG : Integrable G) (a : ℂ)
    (hF : ∀ x, F x = a * (compactTorusHeat4 L t x : ℂ) + G x) :
    (∫ x, uvScaledRelativeWeight r p x * ‖F x - (∫ z, F z) * (compactTorusHeat4 L t x : ℂ)‖) ≤
      (1 + ∫ x, uvScaledRelativeWeight r p x * compactTorusHeat4 L t x) *
        (∫ x, uvScaledRelativeWeight r p x * ‖G x‖) := by
  let w := uvScaledRelativeWeight r p (L := L)
  let K := compactTorusHeat4 L t
  have hw : Continuous w := uvScaledRelativeWeight_continuous r p L
  have hw₁ (x : PAMTorus L) : 1 ≤ w x := uvScaledRelativeWeight_one_le hr p x
  have hw₀ (x : PAMTorus L) : 0 ≤ w x := zero_le_one.trans (hw₁ x)
  have hK₀ (x : PAMTorus L) : 0 ≤ K x := periodHeat4Real_nonneg _ _ _
  have hK : Continuous K := uvCompactTorusHeat4_continuous ht
  have hIK : Integrable K := hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIweightedK : Integrable (fun x ↦ w x * K x) :=
    (hw.mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIC : Integrable (fun x ↦ a * (K x : ℂ)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hK)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hMass (x : PAMTorus L) : F x - (∫ z, F z) * (K x : ℂ) = G x - (∫ z,G z) * (K x : ℂ) := by
    have hMF : (∫ z, F z) = a + ∫ z,G z := by
      simp_rw [hF]
      rw [integral_add hIC hG,integral_const_mul,integral_complex_ofReal,compactTorusHeat4_mass L ht,
        Complex.ofReal_one,mul_one]
    rw [hMF,hF]
    ring
  obtain ⟨B,hB⟩ := (isCompact_range hw).bddAbove
  have hWG : Integrable (fun x ↦ w x * ‖G x‖) := by
    refine (hG.norm.const_mul B).mono' (hw.measurable.aestronglyMeasurable.mul hG.norm.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ x) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hB ⟨x,rfl⟩) (norm_nonneg _)
  have hGM : ‖∫ x,G x‖ ≤ ∫ x, w x * ‖G x‖ := (norm_integral_le_integral_norm G).trans
    (integral_mono hG.norm hWG (fun x ↦ le_mul_of_one_le_left (norm_nonneg _) (hw₁ x)))
  have hWKI : Integrable (fun x ↦ ‖∫ z,G z‖ * (w x * K x)) := hIweightedK.const_mul _
  have hDom (x : PAMTorus L) : w x * ‖G x - (∫ z, G z) * (K x : ℂ)‖ ≤
      w x * ‖G x‖ + ‖∫ z,G z‖ * (w x * K x) := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw₀ x)).trans_eq ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hK₀ x)]
    ring
  have hGI : Integrable (fun x ↦ w x * ‖G x - (∫ z, G z) * (K x : ℂ)‖) := by
    have hRight : Integrable (fun x ↦ (∫ z, G z) * (K x : ℂ)) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hK)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine (hWG.add hWKI).mono' (hw.measurable.aestronglyMeasurable.mul (hG.sub hRight).norm.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    change ‖w x * ‖G x - (∫ z,G z)*(K x : ℂ)‖‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ x) (norm_nonneg _))]
    exact hDom x
  calc
    _ = ∫ x, w x * ‖G x - (∫ z, G z) * (K x : ℂ)‖ := by
      apply integral_congr_ae
      exact .of_forall fun x ↦ congrArg (fun z : ℂ ↦ w x * ‖z‖) (hMass x)
    _ ≤ ∫ x, w x * ‖G x‖ + ‖∫ z,G z‖ * (w x * K x) := integral_mono hGI (hWG.add hWKI) hDom
    _ = (∫ x, w x * ‖G x‖) + ‖∫ z,G z‖ * (∫ x,w x * K x) := by
      rw [integral_add hWG hWKI,integral_const_mul]
    _ ≤ _ := by
      rw [add_mul,one_mul,mul_comm (∫ x,w x*K x)]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hGM (integral_nonneg (fun x ↦ mul_nonneg (hw₀ x) (hK₀ x)))) _

end FixedMass
