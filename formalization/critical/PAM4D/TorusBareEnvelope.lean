import PAM4D.TorusBareReality

/-! Bounds and reality for the evaluated microscopic bare potential. -/

open Finset MeasureTheory Polynomial
open scoped BigOperators ComplexConjugate ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T, ℂ) →L[ℂ] C(T, ℂ)

theorem stochasticNormalizedBarePolynomial_vanishesBelow_two (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hm : 0 < (m*u).re)
    (N : ℕ) (g : ℝ) :
    VanishesBelow 2 (stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N
      (angledConvolutionResolvent4 L hu huRe m hm) g) := by
  intro d hd
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases hd' with rfl | rfl
  · exact stochasticNormalizedBarePolynomial_coeff_zero A hAM hMom _ N g
  · by_cases hN : 1 ≤ N
    · exact stochasticNormalizedBarePolynomial_odd_coeff_zero W hφ hM ξ hξ hV A hA hAM hMom
        (angledResolventHeat4 L u m) (angledResolventHeat4_measurable hu huRe)
        (angledResolventHeat4_integrable L hu huRe m hm) N 1 g hN (by decide)
    · exact stochasticNormalizedBarePolynomial_coeff_above A hAM hMom _ N 1 g (lt_of_not_ge hN)

theorem stochasticNormalizedBarePolynomial_natDegree_le (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : Op) (g : ℝ) :
    (stochasticNormalizedBarePolynomial A hA hMom (0 : T) N K g).natDegree ≤ N := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  exact stochasticNormalizedBarePolynomial_coeff_above A hA hMom K N n g hn

/-- The retained microscopic coefficient budget bounds the entire
evaluated bare potential, uniformly in the truncation degree. -/
theorem stochasticNormalizedBarePolynomial_scaled_eval_one_norm_le
    (A : Ω → C(T, ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : Op) (g : ℝ) {ε D : ℝ} (hε : 0 < ε) :
    let Q := stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N K g
    uvTruncatedCoefficientL1 N (ε ^ 2 • Q) ≤ D → ‖Q.eval 1‖ ≤ D * ε⁻¹ ^ 2 := by
  intro Q hQ
  have hDegree : Q.natDegree < N + 1 := Nat.lt_succ_of_le
    (stochasticNormalizedBarePolynomial_natDegree_le A hAM hMom N K g)
  have hEval : ‖Q.eval 1‖ ≤ uvTruncatedCoefficientL1 N Q := by
    rw [eval_eq_sum_range' hDegree, uvTruncatedCoefficientL1]
    simpa only [one_pow, mul_one, one_mul] using norm_sum_le (range (N+1)) (fun j ↦ Q.coeff j)
  have hScaled : uvTruncatedCoefficientL1 N (ε ^ 2 • Q) = ε ^ 2 * uvTruncatedCoefficientL1 N Q := by
    simp only [uvTruncatedCoefficientL1, Polynomial.coeff_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ε), mul_sum]
  rw [hScaled] at hQ
  rw [inv_pow, ← div_eq_mul_inv]
  exact hEval.trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr (by simpa only [mul_comm] using hQ))

/-- At real mass the evaluated microscopic counterterm itself is real,
including after summing every retained homogeneous term. -/
theorem stochasticNormalizedBarePolynomial_eval_one_realMass (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (g : ℝ) {a : ℝ} (ha : 0 < a) :
    let hm : 0 < ((a : ℂ) * 1).re := by simpa only [mul_one, Complex.ofReal_re] using ha
    let K := angledConvolutionResolvent4 L (u := 1) norm_one (by norm_num) a hm
    let Q := stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N K g
    ((Q.eval 1).re : ℂ) = Q.eval 1 := by
  intro hm K Q
  have hDegree : Q.natDegree < N + 1 := Nat.lt_succ_of_le
    (stochasticNormalizedBarePolynomial_natDegree_le A hAM hMom N K g)
  have hEval : conj (Q.eval 1) = Q.eval 1 := by
    rw [eval_eq_sum_range' hDegree]
    simp only [one_pow, mul_one, one_mul, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact stochasticNormalizedBarePolynomial_coeff_conj_realMass W hφ hM ξ hξ hV A hA hAM hMom
      N j g ha (Nat.le_of_lt_succ (mem_range.mp hj))
  have hi : (Q.eval 1).im = 0 := by
    have h := congrArg Complex.im hEval
    simp only [Complex.conj_im] at h
    linarith
  exact Complex.ext rfl (by simpa only [Complex.ofReal_im, hi])

theorem stochasticNormalizedBarePolynomial_shift_bound
    (A : Ω → C(T, ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : Op) (g : ℝ) {ε D : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let Q := stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N K g
    uvTruncatedCoefficientL1 N (ε ^ 2 • Q) ≤ D → |-(1 + (Q.eval 1).re)| ≤ (1 + D) * ε⁻¹ ^ 2 := by
  intro Q hQ
  rw [abs_neg]
  have hInv : 1 ≤ ε⁻¹ ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (one_le_inv₀ hε |>.mpr hε₁) 2
  have hRe := (Complex.abs_re_le_norm (Q.eval 1)).trans
    (stochasticNormalizedBarePolynomial_scaled_eval_one_norm_le A hAM hMom N K g hε hQ)
  calc
    _ ≤ 1 + |(Q.eval 1).re| := by simpa only [abs_one] using abs_add_le (1 : ℝ) (Q.eval 1).re
    _ ≤ ε⁻¹ ^ 2 + D * ε⁻¹ ^ 2 := add_le_add hInv hRe
    _ = _ := by ring

theorem stochasticNormalizedBarePolynomial_physical_shift_bound
    (A : Ω → C(T, ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : Op) {Aq Λ coupling ε : ℝ} (hAq : 0 ≤ Aq) (hΛ : |coupling| ≤ Λ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hLog : 1 ≤ -Real.log ε) :
    let g := coupling / Real.sqrt (-Real.log ε)
    let Q := stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N K g
    uvTruncatedCoefficientL1 N (ε ^ 2 • Q) ≤ Aq * g^2 →
      |-(1 + (Q.eval 1).re)| ≤ (1 + Aq * Λ^2) * ε⁻¹ ^ 2 := by
  intro g Q hQ
  have hg : g^2 ≤ Λ^2 := by
    dsimp only [g]
    rw [div_pow, Real.sq_sqrt (zero_le_one.trans hLog)]
    exact (div_le_self (sq_nonneg coupling) hLog).trans (by
      rw [← sq_abs coupling]
      exact pow_le_pow_left₀ (abs_nonneg _) hΛ 2)
  exact stochasticNormalizedBarePolynomial_shift_bound A hAM hMom N K g hε hε₁
    (hQ.trans (mul_le_mul_of_nonneg_left hg hAq))

end PAM4D
