import PAM4D.NormalizedBareCoefficients

/-! Polynomial moment envelopes form an algebra on the noise probability space. -/

open MeasureTheory Polynomial
open scoped Polynomial

noncomputable section

namespace PAM4D

variable {Ω R : Type*} [MeasurableSpace Ω] [NormedRing R] [NormedAlgebra ℝ R]

/-- Polynomial-growth, strongly measurable functions of the sampled
envelope. All their coefficient products remain integrable when the
envelope has moments of every finite degree. -/
def polynomialEnvelopeAlgebra (B : Ω → ℝ) (hB : ∀ ω, 1 ≤ B ω) : Subalgebra ℝ (Ω → R) where
  carrier := {f | StronglyMeasurable f ∧ ∃ c : ℝ, 0 ≤ c ∧ ∃ d : ℕ, ∀ ω, ‖f ω‖ ≤ c * B ω ^ d}
  zero_mem' := ⟨stronglyMeasurable_const, 0, le_rfl, 0, fun ω => by simp⟩
  one_mem' := ⟨stronglyMeasurable_const, ‖(1 : R)‖, norm_nonneg _, 0, fun ω => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, c, hc, d, hF⟩ ⟨hg, k, hk, e, hG⟩
    refine ⟨hf.add hg, c + k, add_nonneg hc hk, max d e, fun ω => ?_⟩
    change ‖f ω + g ω‖ ≤ (c + k) * B ω ^ max d e
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((hF ω).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hB ω) (le_max_left d e)) hc))
      ((hG ω).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hB ω) (le_max_right d e)) hk)))
  mul_mem' := by
    rintro f g ⟨hf, c, hc, d, hF⟩ ⟨hg, k, hk, e, hG⟩
    refine ⟨hf.mul hg, c * k, mul_nonneg hc hk, d + e, fun ω => ?_⟩
    change ‖f ω * g ω‖ ≤ c * k * B ω ^ (d + e)
    rw [pow_add, mul_mul_mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul (hF ω) (hG ω) (norm_nonneg _)
      (mul_nonneg hc (pow_nonneg (zero_le_one.trans (hB ω)) _)))
  algebraMap_mem' := fun r => ⟨stronglyMeasurable_const, ‖algebraMap ℝ R r‖, norm_nonneg _, 0,
    fun ω => by simp⟩

/-- Constants in the coefficient algebra. -/
def polynomialEnvelopeConst {B : Ω → ℝ} (hB : ∀ ω, 1 ≤ B ω) :
    R →ₐ[ℝ] polynomialEnvelopeAlgebra (R := R) B hB where
  toFun := fun r => ⟨fun _ => r, stronglyMeasurable_const, ‖r‖, norm_nonneg _, 0, fun ω => by simp⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' := fun _ _ => rfl
  map_add' := fun _ _ => rfl
  commutes' := fun _ => rfl

/-- Evaluation at a fixed sample, preserving all finite vertex algebra. -/
def polynomialEnvelopeEval {B : Ω → ℝ} (hB : ∀ ω, 1 ≤ B ω) (ω : Ω) :
    polynomialEnvelopeAlgebra (R := R) B hB →ₐ[ℝ] R where
  toFun f := f.val ω
  map_one' := rfl
  map_zero' := rfl
  map_mul' := fun _ _ => rfl
  map_add' := fun _ _ => rfl
  commutes' := fun _ => rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem polynomialEnvelope_test_integrable {B : Ω → ℝ} {hB : ∀ ω, 1 ≤ B ω} {P : Measure Ω}
    (hMom : ∀ d : ℕ, Integrable (fun ω => B ω ^ d) P) (J : R →L[ℝ] E)
    (f : polynomialEnvelopeAlgebra B hB) :
    Integrable (fun ω => J (f.val ω)) P := by
  obtain ⟨hf, c, hc, d, hF⟩ := f.property
  refine ((hMom d).const_mul (‖J‖ * c)).mono' (J.continuous.comp_stronglyMeasurable hf).aestronglyMeasurable ?_
  exact .of_forall fun ω => (J.le_opNorm _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF ω) (norm_nonneg _))

/-- Integration of the tested random coefficient is genuinely linear on
the moment-envelope algebra. -/
def polynomialEnvelopeMean [CompleteSpace E] {B : Ω → ℝ} {hB : ∀ ω, 1 ≤ B ω} {P : Measure Ω}
    (hMom : ∀ d : ℕ, Integrable (fun ω => B ω ^ d) P) (J : R →L[ℝ] E) :
    polynomialEnvelopeAlgebra (R := R) B hB →ₗ[ℝ] E where
  toFun f := ∫ ω, J (f.val ω) ∂P
  map_add' f g := by
    change (∫ ω, J (f.val ω + g.val ω) ∂P) = _
    simp_rw [map_add]
    exact integral_add (polynomialEnvelope_test_integrable hMom J f)
      (polynomialEnvelope_test_integrable hMom J g)
  map_smul' c f := by
    change (∫ ω, J (c • f.val ω) ∂P) = c • ∫ ω, J (f.val ω) ∂P
    simp_rw [map_smul]
    exact integral_smul c _

end PAM4D
