import FixedMass.PhysicalInsertedGaussianScore
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Truncation estimates for the expected conditional Gaussian score,
with the bad-event cost controlled by a second moment. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

theorem integral_indicator_mul_le_sqrt_measure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set Ω} (hS : MeasurableSet S) {C : Ω → ℝ}
    (hC : MemLp C 2 P) (hC₀ : ∀ p, 0 ≤ C p) :
    (∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p*C p ∂P) ≤
      Real.sqrt (P.real S)*Real.sqrt (∫ p, C p^2 ∂P) := by
  let Z := S.indicator (fun _ : Ω ↦ (1 : ℝ))
  have hZ : MemLp Z 2 P := (memLp_const (1 : ℝ)).indicator hS
  have hZ₀ (p : Ω) : 0 ≤ Z p := indicator_nonneg (fun _ _ ↦ zero_le_one) p
  have hSq (p : Ω) : (Z p)^2 = Z p := by
    by_cases h : p ∈ S <;> simp [Z,h]
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (ae_of_all _ hZ₀) (ae_of_all _ hC₀) (by rwa [hTwo]) (by rwa [hTwo])
  have hMass : (∫ p, Z p ∂P) = P.real S := integral_indicator_one hS
  simpa only [Real.sqrt_eq_rpow,show (2 : ℝ) = (2 : ℕ) by norm_num,Real.rpow_natCast,
    hSq,hMass] using h

theorem integral_bounded_observable_score_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set Ω} (hS : MeasurableSet S) {A C : Ω → ℝ}
    (hA : Measurable A) (hC : MemLp C 2 P) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hA₀ : ∀ p, 0 ≤ A p) (hA₁ : ∀ p, A p ≤ M) (hC₀ : ∀ p, 0 ≤ C p)
    (hCut : ∀ p ∉ S, C p ≤ K) :
    (∫ p, A p*C p ∂P) ≤ K*(∫ p, A p ∂P)+
      M*(Real.sqrt (P.real S)*Real.sqrt (∫ p, C p^2 ∂P)) := by
  let Z := S.indicator (fun _ : Ω ↦ (1 : ℝ))
  have hZ : MemLp Z 2 P := (memLp_const (1 : ℝ)).indicator hS
  have hA' : MemLp A 2 P := (memLp_const M).mono' hA.aestronglyMeasurable
    (ae_of_all _ fun p ↦ (Real.norm_of_nonneg (hA₀ p)).trans_le (hA₁ p))
  have hAI : Integrable A P := hA'.integrable one_le_two
  have hInt : Integrable (fun p ↦ A p*C p) P := hA'.integrable_mul hC
  have hZI : Integrable (fun p ↦ Z p*C p) P := hZ.integrable_mul hC
  have hPt (p : Ω) : A p*C p ≤ K*A p+M*(Z p*C p) := by
    by_cases h : p ∈ S
    · simp only [Z,indicator_of_mem h,one_mul]
      exact (mul_le_mul_of_nonneg_right (hA₁ p) (hC₀ p)).trans
        (le_add_of_nonneg_left (mul_nonneg hK (hA₀ p)))
    · simp only [Z,indicator_of_not_mem h,zero_mul,mul_zero,add_zero]
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (hCut p h) (hA₀ p)
  calc
    _ ≤ ∫ p, K*A p+M*(Z p*C p) ∂P := integral_mono hInt
      ((hAI.const_mul K).add (hZI.const_mul M)) hPt
    _ = K*(∫ p, A p ∂P)+M*(∫ p, Z p*C p ∂P) := by
      rw [integral_add (hAI.const_mul K) (hZI.const_mul M),integral_const_mul,integral_const_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (integral_indicator_mul_le_sqrt_measure hS hC hC₀) hM) _

/-- A square-exponential tail absorbs an exponential second-moment
factor and still gives any prescribed linear exponential decay. -/
theorem exp_mul_sqrt_quadratic_tail_le {r K d M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hSize : 2*(d+K) ≤ r*L) :
    Real.exp (d*L)*Real.sqrt (M*Real.exp (-(r*L^2))) ≤
      Real.sqrt M*Real.exp (-(K*L)) := by
  rw [Real.sqrt_mul hM,← Real.exp_half,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (Real.exp_le_exp).mpr
  have h := mul_le_mul_of_nonneg_right hSize hL
  nlinarith only [h]

end FixedMass
