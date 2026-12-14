import FixedMass.QuadraticTightnessSign
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Transfer from random tests to random matrix tails

Integrating the finite sign estimate gives a bound for the squared norm
of a random matrix using only scalar tail bounds. No matrix moments
with respect to the original probability space are required.
-/

open Finset MeasureTheory Set
open scoped BigOperators ENNReal

namespace FixedMass

noncomputable section

variable {Ω 𝔽 : Type*} [MeasurableSpace Ω] [Fintype 𝔽]

private theorem integral_expect (μ : Measure Ω) (F : 𝔽 → Ω → ℝ)
    (hF : ∀ s, Integrable (F s) μ) :
    (∫ ω, 𝔼 s, F s ω ∂μ) = 𝔼 s, (∫ ω, F s ω ∂μ) := by
  simp only [Finset.expect, NNRat.smul_def]
  rw [integral_const_mul, integral_finset_sum (s := Finset.univ) (fun s _ ↦ hF s)]

/-- Integrating a finite test family with a pointwise positive fraction
of successful tests. The estimate is valid for a finite measure. -/
theorem finite_test_matrix_tail (μ : Measure Ω) [IsFiniteMeasure μ] [Nonempty 𝔽]
    {S : Set Ω} (hS : MeasurableSet S) {T : 𝔽 → Set Ω} (hT : ∀ i, MeasurableSet (T i))
    {q δ : ℝ} (hq : 0 < q)
    (htest : ∀ i, μ.real (T i) ≤ δ)
    (hfraction : ∀ ω ∈ S, q ≤ 𝔼 i, (T i).indicator (fun _ ↦ (1 : ℝ)) ω) :
    μ.real S ≤ δ / q := by
  classical
  let F (i : 𝔽) : Ω → ℝ := (T i).indicator (fun _ ↦ 1)
  let lower : Ω → ℝ := fun ω ↦ q * S.indicator (fun _ ↦ 1) ω
  have hFi (i : 𝔽) : Integrable (F i) μ := (integrable_const _).indicator (hT i)
  have hlow : Integrable lower μ := ((integrable_const _).indicator hS).const_mul q
  have havg : Integrable (fun ω ↦ 𝔼 i, F i ω) μ := by
    simp only [Finset.expect, NNRat.smul_def]
    exact (integrable_finset_sum _ (fun i _ ↦ hFi i)).const_mul _
  have h_point (ω : Ω) : lower ω ≤ 𝔼 i, F i ω := by
    by_cases h : ω ∈ S
    · simpa [lower, F, h] using hfraction ω h
    · simp [lower, h]
      exact Finset.expect_nonneg (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  apply (le_div_iff₀ hq).2
  calc
    _ = ∫ ω, lower ω ∂μ := by
      change μ.real S * q = ∫ ω, q * S.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
      rw [integral_const_mul, integral_indicator_const _ hS, smul_eq_mul, mul_one, mul_comm]
    _ ≤ ∫ ω, 𝔼 i, F i ω ∂μ := integral_mono hlow havg h_point
    _ = 𝔼 i, μ.real (T i) := by
      rw [integral_expect μ F hFi]
      simp [F, integral_indicator_one, hT]
    _ ≤ δ := Finset.expect_le univ_nonempty fun i _ ↦ htest i

/-- A uniform scalar tail bound for every sign pair yields a
dimension-independent tail bound for the Hilbert–Schmidt norm. -/
theorem matrixSquaredNorm_tail_le (μ : Measure Ω) [IsFiniteMeasure μ]
    {m n : ℕ} (B : Ω → Fin m → Fin n → ℝ)
    (hB : ∀ i j, Measurable fun ω ↦ B ω i j) {a δ : ℝ} (ha : 0 ≤ a)
    (hTail : ∀ (s : Fin m → Bool) (t : Fin n → Bool),
      μ.real {ω | a < |signBilinear (B ω) s t|} ≤ δ) :
    μ.real {ω | 2 * a ^ 2 < matrixSquaredNorm (B ω)} ≤ 36 * δ := by
  classical
  let S := {ω | 2 * a ^ 2 < matrixSquaredNorm (B ω)}
  let T (p : (Fin n → Bool) × (Fin m → Bool)) := {ω | a < |signBilinear (B ω) p.2 p.1|}
  have hS : MeasurableSet S := by
    apply measurableSet_lt measurable_const
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (hB i j).pow_const _
  have hT (p : (Fin n → Bool) × (Fin m → Bool)) : MeasurableSet (T p) := by
    apply measurableSet_lt measurable_const
    apply (continuous_abs.measurable.comp)
    change Measurable fun ω ↦
      ∑ i, (∑ j, B ω i j * randomSign (p.1 j)) * randomSign (p.2 i)
    exact Finset.measurable_sum _ fun i _ ↦
      (Finset.measurable_sum _ (fun j _ ↦ (hB i j).mul_const _)).mul_const _
  have hFraction (ω : Ω) (hω : ω ∈ S) :
      1 / 36 ≤ 𝔼 i, (T i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    have hω' : 2 * a ^ 2 < matrixSquaredNorm (B ω) := hω
    simpa [T, Set.indicator] using signBilinear_tail_ge (B ω) ha
      ((by positivity : 0 ≤ 2 * a ^ 2).trans_lt hω') hω'.le
  convert finite_test_matrix_tail μ hS hT (by norm_num : (0 : ℝ) < 1 / 36)
    (fun p ↦ hTail p.2 p.1) hFraction using 1
  ring

end
end FixedMass
