import PAM4D.StochasticMomentCumulant
import PAM4D.GaussianMoment
import PAM4D.UVBinaryCumulant

/-!
# Gaussian identification for actual degree blocks
-/

open Filter Finset Function MeasureTheory
open scoped BigOperators Classical Topology

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem realTestedCumulant_one (X : Ω → ℝ) :
    realTestedCumulant P X 1 = ∫ ω, X ω ∂P := by
  apply Complex.ofReal_injective
  rw [realTestedCumulant_ofReal, uvOrderedCumulant_fin_one, integral_complex_ofReal]

theorem realTestedCumulant_two (X : Ω → ℝ) :
    realTestedCumulant P X 2 = (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 := by
  apply Complex.ofReal_injective
  rw [realTestedCumulant_ofReal, uvOrderedCumulant_two, Complex.ofReal_sub, Complex.ofReal_pow]
  simp only [pow_two, integral_complex_ofReal, Complex.ofReal_mul]
  have h : (∫ ω, (X ω : ℂ) * (X ω : ℂ) ∂P) = ((∫ ω, X ω * X ω ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [h]

set_option maxHeartbeats 850000 in
/-- The high-cumulant bound after summing and normalizing the actual
finite degree block. The product integrability is used in each Bochner
moment of the exact stochastic multilinear expansion. -/
theorem realTestedCumulant_degreeBlock_bound {k N : ℕ} (hk : 2 ≤ k) (hN : 0 < N)
    {g C : ℝ} (hg : g ≠ 0) (X : Fin N → Ω → ℝ)
    (hI : ∀ a : Fin k → Fin N, ∀ (p : Setoid (Fin k)) (b : Quotient p),
      Integrable (fun ω ↦ ∏ j : UVDependentBlock p b, (X (a j.1) ω : ℂ)) P)
    (hNorm : ∀ a : Fin k → Fin N,
      ‖uvOrderedCumulant P (fun i ω ↦ (X (a i) ω : ℂ))‖ ≤ C * (g ^ 2) ^ (k - 1)) :
    |realTestedCumulant P (fun ω ↦ g⁻¹ * ∑ d, X d ω) k| ≤
      ((N : ℝ) ^ k * C) * |g| ^ (k - 2) := by
  classical
  letI : Inhabited (Fin N) := ⟨⟨0,hN⟩⟩
  have hgabs : |g| ≠ 0 := abs_ne_zero.mpr hg
  have hpow : k + (k - 2) = 2 * (k - 1) := by omega
  have hf : (|g|⁻¹) ^ k * (g ^ 2) ^ (k - 1) = |g| ^ (k - 2) := by
    rw [← sq_abs, ← pow_mul, ← hpow, pow_add, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hgabs), one_mul]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, realTestedCumulant_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  rw [uvOrderedCumulant_mul_slots (P := P)]
  rw [uvOrderedCumulant_sum_choices (P := P) (fun _ d ω ↦ (X d ω : ℂ)) hI]
  simp only [norm_mul, prod_const, card_univ, Fintype.card_fin, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_inv]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ hNorm a) (by positivity)).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_pi, prod_const, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  calc
    _ = ((N : ℝ) ^ k * C) * ((|g|⁻¹) ^ k * (g ^ 2) ^ (k - 1)) := by ring
    _ = _ := by rw [hf]

/-- Uniform Gaussian characteristic approximation for the literal
normalized stochastic test blocks. The actual cumulant formula
provides all moment identities needed by the convergence argument. -/
theorem realTestedDegreeBlock_uniform_gaussian [IsProbabilityMeasure P]
    {ι J : Type*} {l : Filter ι} [l.IsCountablyGenerated] {N : ℕ} (hN : 0 < N)
    {g : ι → ℝ} (hg : Tendsto g l (𝓝 0)) {C : ℕ → ℝ} {D : ℝ} (t : ℝ)
    (X : ι → J → Fin N → Ω → ℝ) :
    let Y (i : ι) (j : J) (ω : Ω) := (g i)⁻¹ * ∑ d, X i j d ω
    (∀ i j, Measurable (Y i j)) →
    (∀ i j r, Integrable (fun ω ↦ Y i j ω ^ r) P) →
    (∀ i j, (∫ ω, Y i j ω ∂P) = 0) →
    (∀ i j, (∫ ω, Y i j ω ^ 2 ∂P) ≤ D) →
    (∀ k ≥ 3, ∀ᶠ i in l, g i ≠ 0 ∧ ∀ j (a : Fin k → Fin N),
      (∀ (p : Setoid (Fin k)) (b : Quotient p),
        Integrable (fun ω ↦ ∏ u : UVDependentBlock p b, (X i j (a u.1) ω : ℂ)) P) ∧
      ‖uvOrderedCumulant P (fun z ω ↦ (X i j (a z) ω : ℂ))‖ ≤ C k * (g i ^ 2) ^ (k - 1)) →
    ∀ η > 0, ∀ᶠ i in l, ∀ j,
      ‖testedCharacteristic P (Y i j) t - centeredGaussianChar (∫ ω, Y i j ω ^ 2 ∂P) t‖ < η := by
  intro Y hY hYI hMean hVar hHigher
  have hFirst (i : ι) (j : J) : realTestedCumulant P (Y i j) 1 = 0 := by
    rw [realTestedCumulant_one, hMean]
  have hSecond (i : ι) (j : J) : realTestedCumulant P (Y i j) 2 = ∫ ω, Y i j ω ^ 2 ∂P := by
    rw [realTestedCumulant_two, hMean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  suffices hh : ∀ k ≥ 3, ∀ δ > 0, ∀ᶠ i in l, ∀ j, |realTestedCumulant P (Y i j) k| < δ by
    simpa only [hSecond] using uniform_gaussian_of_cumulants (l := l)
      gaussianMomentCriterion hY hYI hFirst (C := D)
      (fun i j ↦ by
        rw [hSecond]
        exact ⟨integral_nonneg (fun _ ↦ sq_nonneg _), hVar i j⟩) hh
      (fun i j r ↦ realTestedCumulant_moment (Y i j) r) t
  intro k hk δ hδ
  have hScale := (hg.abs.pow (k - 2)).const_mul ((N : ℝ) ^ k * C k)
  have hne : k - 2 ≠ 0 := by omega
  simp only [abs_zero, zero_pow hne, mul_zero] at hScale
  filter_upwards [hHigher k hk, hScale.eventually (Iio_mem_nhds hδ)] with i hi hSmall j
  exact (realTestedCumulant_degreeBlock_bound (P := P) (by omega) hN hi.1 (X i j)
    (fun a ↦ (hi.2 j a).1) (fun a ↦ (hi.2 j a).2)).trans_lt hSmall

end PAM4D
