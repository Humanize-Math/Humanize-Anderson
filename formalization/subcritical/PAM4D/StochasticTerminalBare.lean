import PAM4D.StochasticPolynomialAlgebra
import PAM4D.PhysicalVertexMoments
import PAM4D.NormalizedBareRecursion

/-! Triangular normalization on the genuine Bochner sample algebra. -/

open Finset MeasureTheory Polynomial
open scoped BigOperators ContinuousMap Polynomial

noncomputable section

namespace PAM4D

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 500000

variable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [CompactSpace X]

private abbrev SampleOperator (X : Type*) [TopologicalSpace X] [CompactSpace X] :=
  C(X, ℂ) →L[ℂ] C(X, ℂ)

omit [MeasurableSpace Ω] in
private theorem noiseEnvelope_one_le (A : Ω → C(X, ℂ)) (ω : Ω) : 1 ≤ 1 + ‖A ω‖ :=
  le_add_of_nonneg_right (norm_nonneg _)

abbrev noisePolynomialSubalgebra (A : Ω → C(X, ℂ)) : Subalgebra ℝ (Ω → SampleOperator X) :=
  polynomialEnvelopeAlgebra (R := SampleOperator X) (fun ω => 1 + ‖A ω‖) (noiseEnvelope_one_le A)

abbrev NoisePolynomialAlgebra (A : Ω → C(X, ℂ)) : Type _ := ↥(noisePolynomialSubalgebra A)

local instance (A : Ω → C(X, ℂ)) : Ring (NoisePolynomialAlgebra A) :=
  (noisePolynomialSubalgebra A).toRing

def noisePolynomialAlgebraRing (A : Ω → C(X, ℂ)) : Ring (NoisePolynomialAlgebra A) := inferInstance

def noisePolynomialMultiplier (A : Ω → C(X, ℂ)) (hA : StronglyMeasurable A) :
    NoisePolynomialAlgebra A :=
  ⟨fun ω => uvBoundedMultiplication (A ω), uvBoundedMultiplication_continuous.comp_stronglyMeasurable hA,
    1, zero_le_one, 1, fun ω => by
      simpa only [one_mul, pow_one] using (uvBoundedMultiplication_norm_le (A ω)).trans
        (le_add_of_nonneg_left zero_le_one)⟩

def noisePolynomialPropagator (A : Ω → C(X, ℂ)) (K : SampleOperator X) :
    NoisePolynomialAlgebra A :=
  polynomialEnvelopeConst (noiseEnvelope_one_le A) K

def noisePolynomialScalar (A : Ω → C(X, ℂ)) : ℂ →+* NoisePolynomialAlgebra A :=
  (polynomialEnvelopeConst (noiseEnvelope_one_le A)).toRingHom.comp
    (algebraMap ℂ (SampleOperator X))

def noisePolynomialScalarLinear (A : Ω → C(X, ℂ)) : ℂ →ₗ[ℝ] NoisePolynomialAlgebra A :=
  LinearMap.comp (polynomialEnvelopeConst (R := SampleOperator X) (noiseEnvelope_one_le A)).toLinearMap
    (LinearMap.restrictScalars ℝ (Algebra.linearMap ℂ (SampleOperator X)))

def zeroModeOperatorTest (x : X) : SampleOperator X →L[ℝ] ℂ :=
  ((ContinuousMap.evalCLM ℂ x).comp (ContinuousLinearMap.apply ℂ C(X, ℂ) (1 : C(X, ℂ)))).restrictScalars ℝ

def noisePolynomialZeroMode {P : Measure Ω} (A : Ω → C(X, ℂ))
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) (x : X) :
    NoisePolynomialAlgebra A →ₗ[ℝ] ℂ :=
  polynomialEnvelopeMean (R := SampleOperator X) (hB := noiseEnvelope_one_le A) hMom (zeroModeOperatorTest x)

theorem noisePolynomialZeroMode_scalar {P : Measure Ω} [IsProbabilityMeasure P] (A : Ω → C(X, ℂ))
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) (x : X) (c : ℂ) :
    noisePolynomialZeroMode A hMom x (noisePolynomialScalarLinear A c) = c := by
  change (∫ _ : Ω, c * 1 ∂P) = c
  simp

def noisePolynomialLinearPotential (A : Ω → C(X, ℂ)) (hA : StronglyMeasurable A) (g : ℝ) :
    (NoisePolynomialAlgebra A)[X] :=
  monomial 1 (g • noisePolynomialMultiplier A hA)

/-- Measurable sample coefficients determine the terminal scalar
counterterm by the actual Bochner zero-mode condition. -/
def stochasticNormalizedBarePolynomial {P : Measure Ω} (A : Ω → C(X, ℂ))
    (hA : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P)
    (x : X) (N : ℕ) (K : SampleOperator X) (g : ℝ) : ℂ[X] :=
  normalizedBarePolynomial (noisePolynomialZeroMode A hMom x) (noisePolynomialScalarLinear A)
    N (noisePolynomialPropagator A K) (noisePolynomialLinearPotential A hA g)

theorem stochasticNormalizedBarePolynomial_coeff_cutoff {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Ω → C(X, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖)^d) P) (x : X) (K : SampleOperator X) (g : ℝ)
    {N N' d : ℕ} (hd : d ≤ N) (hN : N ≤ N') :
    (stochasticNormalizedBarePolynomial A hA hMom x N K g).coeff d =
      (stochasticNormalizedBarePolynomial A hA hMom x N' K g).coeff d := by
  unfold stochasticNormalizedBarePolynomial
  apply normalizedBarePolynomial_coeff_cutoff _ _ (noisePolynomialZeroMode_scalar A hMom x) _ _ _ hd hN
  intro j hj
  exact coeff_monomial_of_ne _ (Nat.ne_of_gt hj)

theorem stochasticNormalizedBarePolynomial_scaled_L1_cutoff_le {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Ω → C(X, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖)^d) P) (x : X) (K : SampleOperator X) (g a : ℝ)
    {N N' : ℕ} (hN : N ≤ N') :
    uvTruncatedCoefficientL1 N (a • stochasticNormalizedBarePolynomial A hA hMom x N K g) ≤
      uvTruncatedCoefficientL1 N' (a • stochasticNormalizedBarePolynomial A hA hMom x N' K g) := by
  unfold uvTruncatedCoefficientL1
  calc
    _ = ∑ d ∈ range (N+1), ‖(a • stochasticNormalizedBarePolynomial A hA hMom x N' K g).coeff d‖ := by
      apply sum_congr rfl
      intro d hd
      rw [Polynomial.coeff_smul, Polynomial.coeff_smul,
        stochasticNormalizedBarePolynomial_coeff_cutoff A hA hMom x K g (Nat.lt_succ_iff.mp (mem_range.mp hd)) hN]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hN)) (fun _ _ _ => norm_nonneg _)

/-- Coefficients of the actual Bochner-normalized counterterm are
homogeneous in the original real coupling. -/
theorem stochasticNormalizedBarePolynomial_rescale_coeff {P : Measure Ω} (A : Ω → C(X, ℂ))
    (hA : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P)
    (x : X) (N : ℕ) (K : SampleOperator X) (g v : ℝ) {d : ℕ} (hd : d ≤ N) :
    (stochasticNormalizedBarePolynomial A hA hMom x N K (v * g)).coeff d =
      v ^ d • (stochasticNormalizedBarePolynomial A hA hMom x N K g).coeff d := by
  have hW : rescaleCoupling (R := NoisePolynomialAlgebra A) v (noisePolynomialLinearPotential A hA g) =
      noisePolynomialLinearPotential A hA (v * g) := by
    simp only [noisePolynomialLinearPotential, rescaleCoupling_monomial, pow_one, smul_smul]
  unfold stochasticNormalizedBarePolynomial
  rw [← hW, normalizedBarePolynomial_rescale_coeff _ _ _ _ _ _ hd]

/-- The physical normalization gives the retained individual coefficients
at a coupling below the reference one. -/
theorem stochasticNormalizedBarePolynomial_physical_coefficient_le {P : Measure Ω}
    (A : Ω → C(X, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P)
    (x : X) (N : ℕ) (K : SampleOperator X) {D g v ε : ℝ} (hε : 0 < ε)
    (hReference : uvTruncatedCoefficientL1 N
      (ε ^ 2 • stochasticNormalizedBarePolynomial A hA hMom x N K g) ≤ D * g ^ 2)
    {q : ℕ} (hq : 1 ≤ q) (hqN : 2 * q ≤ N) :
    ‖(stochasticNormalizedBarePolynomial A hA hMom x N K (v * g)).coeff (2 * q)‖ ≤
      D * ε⁻¹ ^ 2 * (v * g) ^ 2 * |v| ^ (2 * q - 2) := by
  have hW : rescaleCoupling (R := NoisePolynomialAlgebra A) v (noisePolynomialLinearPotential A hA g) =
      noisePolynomialLinearPotential A hA (v * g) := by
    simp only [noisePolynomialLinearPotential, rescaleCoupling_monomial, pow_one, smul_smul]
  unfold stochasticNormalizedBarePolynomial at *
  rw [← hW]
  exact normalizedBarePolynomial_physical_coefficient_le _ _ _ _ _ hε hReference hq hqN

private theorem normalizedPotential_coeff_above_steps {R E : Type*} [Ring R] [AddCommGroup E]
    (M : R →+ E) (J : E →+ R) (N : ℕ) (K W : R[X]) {q d : ℕ} (h : q < d) :
    (normalizedPotential M J N K W q).coeff d = W.coeff d := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [normalizedPotential, coeff_sub, coeff_monomial_of_ne _ (Nat.ne_of_lt h), sub_zero]
    exact ih (by omega)

private theorem normalizedPotential_eq_sub_bareMap {R : Type*} [Ring R] [Algebra ℝ R]
    (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R) (S : ℂ →+* R) (hJ : ∀ c, J c = S c)
    (hMJ : ∀ c, M (J c) = c) (N : ℕ) (G : R) (W : R[X]) :
    normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) W N =
      W - (normalizedBarePolynomial M J N G W).map S := by
  ext j
  simp only [coeff_sub, coeff_map]
  by_cases hj : j ≤ N
  · have h := normalizedBarePolynomial_corrects M J hMJ N G W hj
    rw [hJ] at h
    rw [← h, sub_sub_cancel]
  · have hz : (normalizedBarePolynomial M J N G W).coeff j = 0 := by
      unfold normalizedBarePolynomial
      rw [finset_sum_coeff]
      apply sum_eq_zero
      intro i hi
      exact coeff_monomial_of_ne _ (by have := mem_range.mp hi; omega)
    rw [normalizedPotential_coeff_above_steps M.toAddMonoidHom J.toAddMonoidHom N (C G) W
      (lt_of_not_ge hj), hz, map_zero, sub_zero]

private theorem uvBoundedPotential_realMonomial (A : C(X, ℂ)) (g : ℝ) (Q : ℂ[X]) :
    uvBoundedPotential A (monomial 1 (g : ℂ)) Q =
      monomial 1 (g • uvBoundedMultiplication A) - Q.map (algebraMap ℂ (SampleOperator X)) := by
  simp only [uvBoundedPotential, map_monomial, C_mul_monomial, Polynomial.map_neg, sub_eq_add_neg]
  congr 2
  rw [← Algebra.commutes (R := ℂ) (g : ℂ) (uvBoundedMultiplication A), ← Algebra.smul_def]
  exact (Complex.coe_smul (E := SampleOperator X) g _)

/-- At each completed step, evaluating the stochastic polynomial on the
sample gives exactly the physical insertion potential with its own bare
scalar coefficients. -/
theorem stochasticNormalizedBarePolynomial_eval_potential {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Ω → C(X, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P)
    (x : X) (N : ℕ) (K : SampleOperator X) (g : ℝ) (ω : Ω) :
    let M := noisePolynomialZeroMode A hMom x
    let J := noisePolynomialScalarLinear A
    let G := noisePolynomialPropagator A K
    let W := noisePolynomialLinearPotential A hA g
    let e := (polynomialEnvelopeEval (noiseEnvelope_one_le A) ω).toRingHom
    (normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) W N).map e =
      uvBoundedPotential (A ω) (monomial 1 (g : ℂ)) (stochasticNormalizedBarePolynomial A hA hMom x N K g) := by
  intro M J G W e
  have hMJ (c : ℂ) : M (J c) = c := noisePolynomialZeroMode_scalar A hMom x c
  rw [normalizedPotential_eq_sub_bareMap M J (noisePolynomialScalar A) (fun _ => rfl) hMJ N G W,
    uvBoundedPotential_realMonomial, Polynomial.map_sub, Polynomial.map_map]
  rw [show e.comp (noisePolynomialScalar A) = algebraMap ℂ (SampleOperator X) from rfl]
  change (monomial 1 (g • noisePolynomialMultiplier A hA)).map e - _ = _
  rw [map_monomial]
  rfl

/-- The next scalar coefficient is the actual tested expected vertex
whose potential uses only the earlier scalar coefficients. -/
theorem stochasticNormalizedBarePolynomial_succ_coeff {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Ω → C(X, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P)
    (x : X) (N : ℕ) (K : SampleOperator X) (g : ℝ) {d : ℕ} (hd : d + 1 ≤ N) :
    (stochasticNormalizedBarePolynomial A hA hMom x N K g).coeff (d + 1) =
      ∫ ω, zeroModeOperatorTest x
        ((finiteVertex (d + 2) (uvBoundedPotential (A ω) (monomial 1 (g : ℂ))
          (stochasticNormalizedBarePolynomial A hA hMom x d K g)) (C K)).coeff (d + 1)) ∂P := by
  let M := noisePolynomialZeroMode A hMom x
  let J := noisePolynomialScalarLinear A
  let G := noisePolynomialPropagator A K
  let W := noisePolynomialLinearPotential A hA g
  let U := normalizedPotential M.toAddMonoidHom J.toAddMonoidHom d (C G) W d
  have hW : VanishesBelow (R := NoisePolynomialAlgebra A) 1 W := by
    intro n hn
    exact coeff_monomial_of_ne _ (Nat.ne_of_gt hn)
  change (normalizedBarePolynomial M J N G W).coeff (d + 1) = _
  rw [normalizedBarePolynomial_succ_coeff M J (noisePolynomialZeroMode_scalar A hMom x) G W hW hd]
  change (∫ ω, zeroModeOperatorTest x
    (polynomialEnvelopeEval (noiseEnvelope_one_le A) ω ((finiteVertex (d + 2) U (C G)).coeff (d + 1))) ∂P) = _
  apply integral_congr_ae
  exact .of_forall fun ω ↦ by
    dsimp only
    congr 1
    let e : NoisePolynomialAlgebra A →+* SampleOperator X :=
      (polynomialEnvelopeEval (R := SampleOperator X) (noiseEnvelope_one_le A) ω).toRingHom
    change e ((finiteVertex (d + 2) U (C G)).coeff (d + 1)) = _
    have hMap : (finiteVertex (d + 2) U (C G)).map e =
        finiteVertex (d + 2) (U.map e) ((C G).map e) :=
      map_finiteVertex (R := (NoisePolynomialAlgebra A)[X]) (S := (SampleOperator X)[X])
        (Polynomial.mapRingHom e) (d + 2) U (C G)
    have hU : U.map e = _ := stochasticNormalizedBarePolynomial_eval_potential A hA hMom x d K g ω
    rw [← coeff_map, hMap, hU, map_C]
    rfl

/-- The scalar polynomial returned by the stochastic recursion makes
the terminal expectation of every retained physical coefficient zero. -/
theorem stochasticNormalizedBarePolynomial_terminal {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Ω → C(X, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P)
    (x : X) (N : ℕ) (K : SampleOperator X) (g : ℝ) {d : ℕ} (hd : d ≤ N) (hd₁ : 1 ≤ d) :
    let Q := stochasticNormalizedBarePolynomial A hA hMom x N K g
    (∫ ω, zeroModeOperatorTest x
      ((finiteVertex (N + 1) (uvBoundedPotential (A ω) (monomial 1 (g : ℂ)) Q) (C K)).coeff d) ∂P) = 0 := by
  intro Q
  let M := noisePolynomialZeroMode A hMom x
  let J := noisePolynomialScalarLinear A
  let G := noisePolynomialPropagator A K
  let W := noisePolynomialLinearPotential A hA g
  let U := normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) W N
  have hW : VanishesBelow (R := NoisePolynomialAlgebra A) 1 W := by
    intro n hn
    exact coeff_monomial_of_ne _ (Nat.ne_of_gt hn)
  have hMJ (c : ℂ) : M (J c) = c := noisePolynomialZeroMode_scalar A hMom x c
  have hNorm := (normalizedPotential_normalization M.toAddMonoidHom J.toAddMonoidHom
    hMJ N (C G) W hW N).2 d hd₁ hd
  have hU : U = W - Q.map (noisePolynomialScalar A) :=
    normalizedPotential_eq_sub_bareMap M J (noisePolynomialScalar A) (fun _ => rfl) hMJ N G W
  have hEval (ω : Ω) : U.map (polynomialEnvelopeEval (noiseEnvelope_one_le A) ω).toRingHom =
      uvBoundedPotential (A ω) (monomial 1 (g : ℂ)) Q := by
    rw [hU, uvBoundedPotential_realMonomial, Polynomial.map_sub, Polynomial.map_map]
    rw [show (polynomialEnvelopeEval (noiseEnvelope_one_le A) ω).toRingHom.comp (noisePolynomialScalar A) =
      algebraMap ℂ (SampleOperator X) from rfl]
    change (monomial 1 (g • noisePolynomialMultiplier A hA)).map
        (polynomialEnvelopeEval (noiseEnvelope_one_le A) ω).toRingHom -
      Q.map (algebraMap ℂ (SampleOperator X)) =
      monomial 1 (g • uvBoundedMultiplication (A ω)) - Q.map (algebraMap ℂ (SampleOperator X))
    rw [map_monomial]
    rfl
  rw [← integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)]
  · exact hNorm
  · change zeroModeOperatorTest x
      (polynomialEnvelopeEval (noiseEnvelope_one_le A) ω ((finiteVertex (N + 1) U (C G)).coeff d)) =
      zeroModeOperatorTest x
        ((finiteVertex (N + 1) (uvBoundedPotential (A ω) (monomial 1 (g : ℂ)) Q) (C K)).coeff d)
    congr 1
    let e : NoisePolynomialAlgebra A →+* SampleOperator X :=
      (polynomialEnvelopeEval (R := SampleOperator X) (noiseEnvelope_one_le A) ω).toRingHom
    change e ((finiteVertex (N + 1) U (C G)).coeff d) = _
    have hMap : (finiteVertex (N + 1) U (C G)).map e =
        finiteVertex (N + 1) (U.map e) ((C G).map e) := by
      have h := map_finiteVertex (R := (NoisePolynomialAlgebra A)[X]) (S := (SampleOperator X)[X])
        (Polynomial.mapRingHom e) (N + 1) U (C G)
      exact h
    rw [← coeff_map, hMap, hEval ω, map_C]
    rfl

end PAM4D
