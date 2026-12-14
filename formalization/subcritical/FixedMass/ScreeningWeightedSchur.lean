import FixedMass.ScreeningCorrectionSchur
import FixedMass.ScreeningWeightedInverse

/-! Weighted estimates for the correction and its first cutoff commutator. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem norm_integral_torusKernel_pair_le_of_schur
    {K : UnitTorus × UnitTorus → ℂ} (hK : Measurable K)
    {Q : UnitTorus × UnitTorus → ℝ} (hQ : Measurable Q)
    {D C : ℝ} (hC : 0 ≤ C) (hD : ∀ z, Q z ≤ D)
    (hDom : ∀ z, ‖K z‖ ≤ Q z)
    (hRow : ∀ x : UnitTorus, (∫ y : UnitTorus, Q (x,y)) ≤ C)
    (hCol : ∀ y : UnitTorus, (∫ x : UnitTorus, Q (x,y)) ≤ C)
    (u v : UnitTorusL2) :
    ‖∫ z : UnitTorus × UnitTorus, conj (v z.1) * K z * u z.2
        ∂((volume : Measure UnitTorus).prod volume)‖ ≤ C * ‖v‖ * ‖u‖ := by
  let μ : Measure UnitTorus := volume
  let ν := μ.prod μ
  have hQ₀ (z : UnitTorus × UnitTorus) : 0 ≤ Q z := (norm_nonneg _).trans (hDom z)
  have hB (z : UnitTorus × UnitTorus) : ‖Q z‖ ≤ D := by rw [Real.norm_of_nonneg (hQ₀ z)]; exact hD z
  have hLeft := (weightedTorusKernel_square_integrable hQ hB v).1
  have hRight := (weightedTorusKernel_square_integrable hQ hB u).2
  let F (z : UnitTorus × UnitTorus) := Real.sqrt (Q z) * ‖v z.1‖
  let G (z : UnitTorus × UnitTorus) := Real.sqrt (Q z) * ‖u z.2‖
  have hF (a : UnitTorus × UnitTorus) : 0 ≤ F a := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hG (a : UnitTorus × UnitTorus) : 0 ≤ G a := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hFm : Measurable F := (Real.continuous_sqrt.measurable.comp hQ).mul
    ((Lp.stronglyMeasurable v).measurable.norm.comp measurable_fst)
  have hGm : Measurable G := (Real.continuous_sqrt.measurable.comp hQ).mul
    ((Lp.stronglyMeasurable u).measurable.norm.comp measurable_snd)
  have hF₂ (z : UnitTorus × UnitTorus) : F z ^ (2 : ℕ) = Q z * ‖v z.1‖ ^ 2 := by
    dsimp only [F]
    rw [mul_pow, Real.sq_sqrt (hQ₀ z)]
  have hG₂ (z : UnitTorus × UnitTorus) : G z ^ (2 : ℕ) = Q z * ‖u z.2‖ ^ 2 := by
    dsimp only [G]
    rw [mul_pow, Real.sq_sqrt (hQ₀ z)]
  have hFL : MemLp F 2 ν := (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 (by simpa only [hF₂] using hLeft)
  have hGL : MemLp G 2 ν := (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).2 (by simpa only [hG₂] using hRight)
  have hI₁ : (∫ z, F z ^ (2 : ℕ) ∂ν) ≤ C * ‖v‖ ^ 2 := by
    simp only [hF₂,ν]
    rw [integral_prod _ hLeft, ← complexL2_integral_norm_sq, ← integral_const_mul]
    refine integral_mono hLeft.integral_prod_left
      (((Lp.memLp v).integrable_norm_pow (p := 2) (by decide)).const_mul C) fun x => ?_
    change (∫ y : UnitTorus, Q (x,y) * ‖v x‖ ^ 2) ≤ C * ‖v x‖ ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hRow x) (sq_nonneg _)
  have hI₂ : (∫ z, G z ^ (2 : ℕ) ∂ν) ≤ C * ‖u‖ ^ 2 := by
    simp only [hG₂,ν]
    rw [integral_prod_symm _ hRight, ← complexL2_integral_norm_sq, ← integral_const_mul]
    refine integral_mono hRight.integral_prod_right
      (((Lp.memLp u).integrable_norm_pow (p := 2) (by decide)).const_mul C) fun y => ?_
    change (∫ x : UnitTorus, Q (x,y) * ‖u y‖ ^ 2) ≤ C * ‖u y‖ ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hCol y) (sq_nonneg _)
  have hConj : (2 : ℝ).HolderConjugate (2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hCs := integral_mul_le_Lp_mul_Lq_of_nonneg hConj (.of_forall hF) (.of_forall hG)
    (by simpa using hFL) (by simpa using hGL)
  have hI : Integrable (fun z => F z * G z) ν := hFL.integrable_mul hGL
  have hW := complexTorusKernelPair_integrable hK (fun z => (hDom z).trans (hD z)) v u
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hW.norm hI fun z => ?_).trans ?_)
  · simp only [norm_mul, Complex.norm_conj, F, G]
    rw [show (Real.sqrt (Q z) * ‖v z.1‖) * (Real.sqrt (Q z) * ‖u z.2‖) =
        (Real.sqrt (Q z)) ^ 2 * ‖v z.1‖ * ‖u z.2‖ by ring, Real.sq_sqrt (hQ₀ z)]
    rw [mul_comm (Q z) ‖v z.1‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDom z) (norm_nonneg _)) (norm_nonneg _)
  · have hCs' : (∫ z, F z * G z ∂ν) ≤
        Real.sqrt (∫ z, F z ^ (2 : ℕ) ∂ν) * Real.sqrt (∫ z, G z ^ (2 : ℕ) ∂ν) := by
      simpa only [Real.sqrt_eq_rpow, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] using hCs
    have h₁ := Real.sqrt_le_sqrt hI₁
    have h₂ := Real.sqrt_le_sqrt hI₂
    refine hCs'.trans ((mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_mul hC, Real.sqrt_mul hC,
      Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg u)]
    rw [show (Real.sqrt C * ‖v‖) * (Real.sqrt C * ‖u‖) =
        (Real.sqrt C) ^ 2 * ‖v‖ * ‖u‖ by ring, Real.sq_sqrt hC]

/-- The operator Schur inequality on the physical torus for a bounded
measurable kernel. -/
theorem norm_boundedIntegralKernelOperator_le_of_schur
    {K : UnitTorus × UnitTorus → ℂ} (hK : Measurable K)
    {B C : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B) (hC : 0 ≤ C)
    (hRow : ∀ x : UnitTorus, (∫ y : UnitTorus, ‖K (x,y)‖) ≤ C)
    (hCol : ∀ y : UnitTorus, (∫ x : UnitTorus, ‖K (x,y)‖) ≤ C) :
    ‖(boundedIntegralKernelOperator (μ := (volume : Measure UnitTorus)) hK hB₀ hB :
      UnitTorusOperator)‖ ≤ C := by
  let L : UnitTorusOperator := boundedIntegralKernelOperator hK hB₀ hB
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  let v := L u
  have h := norm_integral_torusKernel_pair_le_of_schur hK hK.norm hC hB
    (fun z => le_rfl (a := ‖K z‖)) hRow hCol u v
  rw [← boundedIntegralKernelOperator_inner hK hB₀ hB u v] at h
  change ‖⟪v,v⟫_ℂ‖ ≤ C * ‖v‖ * ‖u‖ at h
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq, pow_two, mul_right_comm C] at h
  change ‖v‖ ≤ C * ‖u‖
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    positivity
  · exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

end FixedMass
