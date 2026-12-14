import PAM4D.ParametrixResidualBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expected norm of the numerical parametrix defect

The good event can use a measurable coefficientwise majorant of the
defect, uniform over the entire numerical coupling interval.
-/

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

variable {Ω R : Type*} [MeasurableSpace Ω] [NormedRing R] {P : Measure Ω}

/-- The (L^2) size used for each numerical operator coefficient. -/
def residualCoefficientL2 (P : Measure Ω) (F : Ω → R) : ℝ :=
  Real.sqrt (∫ ω, ‖F ω‖ ^ 2 ∂P)

theorem residualCoefficientL2_eLpNorm {F : Ω → R} (hF : MemLp F 2 P) :
    eLpNorm F 2 P = ENNReal.ofReal (residualCoefficientL2 P F) := by
  rw [hF.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [residualCoefficientL2, ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    Real.rpow_two, Real.sqrt_eq_rpow]

theorem residualCoefficientL2_add_le {F G : Ω → R} (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    residualCoefficientL2 P (F + G) ≤ residualCoefficientL2 P F + residualCoefficientL2 P G := by
  have h := eLpNorm_add_le hF.aestronglyMeasurable hG.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hF0 : 0 ≤ residualCoefficientL2 P F := Real.sqrt_nonneg _
  have hG0 : 0 ≤ residualCoefficientL2 P G := Real.sqrt_nonneg _
  rw [residualCoefficientL2_eLpNorm (hF.add hG), residualCoefficientL2_eLpNorm hF,
    residualCoefficientL2_eLpNorm hG, ← ENNReal.ofReal_add hF0 hG0] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hF0 hG0)).mp h

theorem residualCoefficientL2_const [IsProbabilityMeasure P] (A : R) :
    residualCoefficientL2 P (fun _ : Ω ↦ A) = ‖A‖ := by
  unfold residualCoefficientL2
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, Real.sqrt_sq (norm_nonneg _)]

theorem integrable_norm_product_of_memLp_two {F G : Ω → R} (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    Integrable (fun ω ↦ ‖F ω * G ω‖) P := by
  refine (hF.norm.integrable_mul hG.norm).mono'
    (hF.aestronglyMeasurable.mul hG.aestronglyMeasurable).norm ?_
  exact .of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_mul_le _ _

theorem integral_norm_product_le_residualL2 {F G : Ω → R} (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    (∫ ω, ‖F ω * G ω‖ ∂P) ≤ residualCoefficientL2 P F * residualCoefficientL2 P G := by
  refine (integral_mono (integrable_norm_product_of_memLp_two hF hG)
    (hF.norm.integrable_mul hG.norm) (fun ω ↦ norm_mul_le _ _)).trans ?_
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (.of_forall fun ω ↦ norm_nonneg (F ω)) (.of_forall fun ω ↦ norm_nonneg (G ω))
    (by simpa using hF.norm) (by simpa using hG.norm)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, residualCoefficientL2] using h

theorem integral_norm_le_residualL2 [IsProbabilityMeasure P] {F : Ω → R} (hF : MemLp F 2 P) :
    (∫ ω, ‖F ω‖ ∂P) ≤ residualCoefficientL2 P F := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (.of_forall fun ω ↦ norm_nonneg (F ω)) (.of_forall fun _ ↦ zero_le_one)
    (by simpa using hF.norm) (memLp_const (1 : ℝ))
  have hP : P.real Set.univ = 1 := by simp [measureReal_def]
  simpa only [mul_one, Real.rpow_two, ← Real.sqrt_eq_rpow, one_pow, integral_const, hP,
    smul_eq_mul, Real.sqrt_one, one_mul, residualCoefficientL2] using h

/-- Over-cutoff indices among the retained parametrix degrees and the
deterministic bare polynomial. -/
def residualBarePairs (N : ℕ) (Q : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Q ×ˢ range (N + 1)).filter (fun p ↦ N < 2 * p.1 + p.2)

/-- Coefficientwise majorant of the exact last-noise and bare terms. -/
def parametrixResidualNormMajorant (N : ℕ) (Q : Finset ℕ) (X : Ω → R)
    (B : ℕ → R) (F : ℕ → Ω → R) (ω : Ω) : ℝ :=
  ‖X ω * F N ω‖ + ∑ p ∈ residualBarePairs N Q, ‖B p.1 * F p.2 ω‖

section Numerical

variable [NormedAlgebra ℝ R]

omit [MeasurableSpace Ω] in
/-- The majorant controls every evaluation of the numerical residual along
the physical homotopy. -/
theorem parametrixResidualNormMajorant_bound (N : ℕ) (Q : Finset ℕ) (X : Ω → R)
    (B : ℕ → R) (F : ℕ → Ω → R) (ω : Ω) {v : ℝ} (hv : |v| ≤ 1) :
    ‖-(v ^ (1 + N) • (X ω * F N ω)) +
       ∑ p ∈ residualBarePairs N Q, v ^ (2 * p.1 + p.2) • (B p.1 * F p.2 ω)‖ ≤
      parametrixResidualNormMajorant N Q X B F ω := by
  have h (d : ℕ) (Y : R) : ‖v ^ d • Y‖ ≤ ‖Y‖ := by
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hv)
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add (h _ _) ((norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ h _ _))

end Numerical

theorem parametrixResidualNormMajorant_integrable [IsProbabilityMeasure P] (N : ℕ) (Q : Finset ℕ)
    (X : Ω → R) (B : ℕ → R) (F : ℕ → Ω → R) (hX : MemLp X 2 P)
    (hF : ∀ j, MemLp (F j) 2 P) : Integrable (parametrixResidualNormMajorant N Q X B F) P := by
  refine (integrable_norm_product_of_memLp_two hX (hF N)).add ?_
  exact integrable_finset_sum _ (fun p _ ↦ integrable_norm_product_of_memLp_two (memLp_const _) (hF p.2))

omit [MeasurableSpace Ω] in
theorem parametrixResidualNormMajorant_nonneg (N : ℕ) (Q : Finset ℕ) (X : Ω → R)
    (B : ℕ → R) (F : ℕ → Ω → R) (ω : Ω) :
    0 ≤ parametrixResidualNormMajorant N Q X B F ω := by
  unfold parametrixResidualNormMajorant
  exact add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- The expected majorant is controlled by one (L^2) product and a
finite sum of bare coefficient norms times the (L^2) operator bounds. -/
theorem parametrixResidualNormMajorant_integral_le [IsProbabilityMeasure P] (N : ℕ) (Q : Finset ℕ)
    (X : Ω → R) (B : ℕ → R) (F : ℕ → Ω → R) (hX : MemLp X 2 P) (hF : ∀ j, MemLp (F j) 2 P) :
    (∫ ω, parametrixResidualNormMajorant N Q X B F ω ∂P) ≤
      residualCoefficientL2 P X * residualCoefficientL2 P (F N) +
        ∑ p ∈ residualBarePairs N Q, ‖B p.1‖ * residualCoefficientL2 P (F p.2) := by
  have hI (p : ℕ × ℕ) : Integrable (fun ω ↦ ‖B p.1 * F p.2 ω‖) P :=
    integrable_norm_product_of_memLp_two (memLp_const _) (hF p.2)
  unfold parametrixResidualNormMajorant
  rw [integral_add (integrable_norm_product_of_memLp_two hX (hF N)) (integrable_finset_sum _ fun p _ ↦ hI p),
    integral_finset_sum _ fun p _ ↦ hI p]
  refine add_le_add (integral_norm_product_le_residualL2 hX (hF N)) (sum_le_sum fun p _ ↦ ?_)
  calc
    _ ≤ ∫ ω, ‖B p.1‖ * ‖F p.2 ω‖ ∂P :=
      integral_mono (hI p) (((hF p.2).norm.integrable (by norm_num)).const_mul ‖B p.1‖)
        (fun ω ↦ norm_mul_le _ _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_norm_le_residualL2 (hF p.2)) (norm_nonneg _)

theorem residualBarePairs_sum {A : Type*} [AddCommMonoid A] (N : ℕ) (Q : Finset ℕ)
    (f : ℕ → ℕ → A) :
    (∑ p ∈ residualBarePairs N Q, f p.1 p.2) =
      (∑ q ∈ Q.filter (fun q ↦ N < 2 * q), f q 0) +
        ∑ j ∈ (range (N + 1)).erase 0,
          ∑ q ∈ Q.filter (fun q ↦ N < 2 * q + j), f q j := by
  classical
  rw [residualBarePairs, sum_filter, sum_product, sum_comm]
  simp_rw [← sum_filter]
  simpa only [add_zero, zero_add, add_comm] using
    (sum_erase_add (range (N + 1)) (fun j ↦ ∑ q ∈ Q.filter (fun q ↦ N < 2 * q + j), f q j)
      (mem_range.mpr (by omega) : 0 ∈ range (N + 1))).symm

/-- The expected physical residual envelope, assuming the operator bounds on
the retained coefficients and on the mollified multiplication operator. -/
theorem parametrixResidualNormMajorant_rate [IsProbabilityMeasure P] (N : ℕ) (Q : Finset ℕ)
    (hN : 2 ≤ N) (hQ : ∀ q ∈ Q, 0 < q)
    (X : Ω → R) (B : ℕ → R) (F : ℕ → Ω → R) (hX : MemLp X 2 P)
    (hF : ∀ j, MemLp (F j) 2 P) {ε L g b C D : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hL : 1 ≤ L) (hg : 0 ≤ g)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 2) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hgscale : g ^ 2 ≤ D * (g * b)) (hnscale : (N : ℝ) * g ^ 2 ≤ D * b ^ 2)
    (hXL : residualCoefficientL2 P X ≤ C * L * ε⁻¹ ^ 3 * g)
    (hFzero : residualCoefficientL2 P (F 0) ≤ C)
    (hFpos : ∀ j, 0 < j → j ≤ N →
      residualCoefficientL2 P (F j) ≤ C * L ^ 2 * ε⁻¹ ^ 2 * g * b ^ (j - 1))
    (hB : ∀ q ∈ Q, ‖B q‖ ≤ C * ε⁻¹ ^ 2 * g ^ 2 * b ^ (2 * q - 2)) :
    (∫ ω, parametrixResidualNormMajorant N Q X B F ω ∂P) ≤
      (5 * C ^ 2 * D) * (L ^ 3 * ε⁻¹ ^ 5 * g * b ^ N) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hL2 (f : Ω → R) : 0 ≤ residualCoefficientL2 P f := Real.sqrt_nonneg _
  have ht := parametrixResidual_bare_tail N Q hN hb (hb₁.trans_lt (by norm_num))
  refine (parametrixResidualNormMajorant_integral_le N Q X B F hX hF).trans ?_
  rw [residualBarePairs_sum N Q (fun q j ↦ ‖B q‖ * residualCoefficientL2 P (F j)), ← add_assoc]
  apply parametrixResidual_three_rates hN hε hε₁ hL hg (sq_nonneg g) hb hb₁ (sq_nonneg C) hD
    hgscale hnscale
  · refine (mul_le_mul hXL (hFpos N (by omega) le_rfl) (hL2 _) (by positivity)).trans_eq ?_
    ring
  · calc
      _ ≤ ∑ q ∈ Q.filter (fun q ↦ N < 2 * q),
          (C ^ 2 * ε⁻¹ ^ 2 * g ^ 2) * b ^ (2 * q - 2) := by
        apply sum_le_sum
        intro q hq
        exact (mul_le_mul (hB q (mem_filter.mp hq).1) hFzero (hL2 _) (by positivity)).trans_eq
          (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ht.1 (by positivity)
  · calc
      _ ≤ ∑ j ∈ (range (N + 1)).erase 0, ∑ q ∈ Q.filter (fun q ↦ N < 2 * q + j),
          (C ^ 2 * L ^ 2 * ε⁻¹ ^ 4 * g ^ 2 * g) * b ^ (2 * q + j - 3) := by
        apply sum_le_sum
        intro j hj
        have hj₀ : 0 < j := Nat.pos_of_ne_zero (ne_of_mem_erase hj)
        have hjN : j ≤ N := by have := mem_range.mp (mem_of_mem_erase hj); omega
        apply sum_le_sum
        intro q hq
        have hqQ := (mem_filter.mp hq).1
        have hdeg : 2 * q + j - 3 = (2 * q - 2) + (j - 1) := by have := hQ q hqQ; omega
        refine (mul_le_mul (hB q hqQ) (hFpos j hj₀ hjN) (hL2 _) (by positivity)).trans_eq ?_
        rw [hdeg, pow_add]
        ring
      _ ≤ _ := by
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

/-- The extended expectation of the residual at each coupling is bounded
by the Bochner expectation of the same majorant. -/
theorem parametrixResidualNormMajorant_lintegral_le [NormedAlgebra ℝ R] [IsProbabilityMeasure P]
    (N : ℕ) (Q : Finset ℕ) (X : Ω → R) (B : ℕ → R) (F : ℕ → Ω → R)
    (hX : MemLp X 2 P) (hF : ∀ j, MemLp (F j) 2 P) {v : ℝ} (hv : |v| ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal ‖-(v ^ (1 + N) • (X ω * F N ω)) +
       ∑ p ∈ residualBarePairs N Q, v ^ (2 * p.1 + p.2) • (B p.1 * F p.2 ω)‖ ∂P) ≤
      ENNReal.ofReal (∫ ω, parametrixResidualNormMajorant N Q X B F ω ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal (parametrixResidualNormMajorant_integrable N Q X B F hX hF)
    (.of_forall (parametrixResidualNormMajorant_nonneg N Q X B F))]
  exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
    (parametrixResidualNormMajorant_bound N Q X B F ω hv)

end PAM4D
