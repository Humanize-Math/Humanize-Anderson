import PAM4D.TorusParametrixDerivative
import PAM4D.PhysicalVertexMoments
import PAM4D.ParametrixOperatorMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation of the expected numerical parametrix in the mass

All sample-dependent terms are finite polynomials in the bounded noise
operator and use only its fixed-cutoff polynomial moments.
-/

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators InnerProductSpace Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ} [Fact (0 < L)]

private theorem torusMassParametrix_coefficientEnvelope {m : ℂ} {ε K : ℝ} (N : ℕ) (Q : Finset ℕ)
    (B : ℕ → ℂ → ℂ) (hK : 1 ≤ K)
    (hG : ∀ z ∈ Metric.ball m ε, ‖torusFreeMassResolvent (L := L) z‖ ≤ K)
    (hB : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖(-B q z) • (1 : PhysicalTorusOperator L)‖ ≤ K) :
    CoefficientEnvelope (fun z X ↦ torusMassParametrix (L := L) N X Q B z) N m ε
      (fun X ↦ 1 + ‖X‖) := by
  let R := PhysicalTorusOperator L
  let E (X : R) := 1 + ‖X‖
  have hE (X : R) : 1 ≤ E X := le_add_of_nonneg_right (norm_nonneg _)
  have hg : CoefficientEnvelope (fun z (_ : R) ↦ C (torusFreeMassResolvent (L := L) z)) N m ε E :=
    .C (fun _ ↦ continuous_const) hK 0 hE (fun z hz _ ↦ by simpa only [pow_zero, mul_one] using hG z hz)
  have hx : CoefficientEnvelope (fun (_ : ℂ) (X : R) ↦ monomial 1 X) N m ε E :=
    .monomial 1 (fun _ ↦ continuous_id) le_rfl 1 hE
      (fun _ _ X ↦ by simpa only [one_mul, pow_one] using (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1) : ‖X‖ ≤ E X))
  have hb : CoefficientEnvelope (fun z (_ : R) ↦ ∑ q ∈ Q, monomial (2 * q) ((-B q z) • (1 : R))) N m ε E := by
    refine .finset_sum hE Q _ fun q hq ↦ .monomial (2 * q) (fun _ ↦ continuous_const) hK 0 hE ?_
    intro z hz _
    simpa only [pow_zero, mul_one] using hB q hq z hz
  have hu : CoefficientEnvelope (fun z X ↦ torusPotentialPolynomial X Q (fun q ↦ algebraMap ℂ R (B q z))) N m ε E := by
    simp only [torusPotentialPolynomial, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Polynomial.monomial_neg, Algebra.algebraMap_eq_smul_one, neg_smul]
    simpa only [neg_smul] using hx.add hE hb
  simp only [torusMassParametrix, torusParametrixPolynomial_eq_neumann, neumann]
  exact hg.mul hE (.finset_sum hE _ _ (fun j _ ↦ (hu.mul hE hg).pow hE j))

private theorem torusMassWardFactor_coefficientEnvelope {m : ℂ} {ε K : ℝ}
    (N : ℕ) (Q : Finset ℕ) (D : ℕ → ℂ → ℂ) (hK : 1 ≤ K)
    (hD : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖D q z • (1 : PhysicalTorusOperator L)‖ ≤ K) :
    CoefficientEnvelope (fun z (_ : PhysicalTorusOperator L) ↦
      (torusMassWardFactor Q (D · z)).map (algebraMap ℂ (PhysicalTorusOperator L))) N m ε
      (fun X ↦ 1 + ‖X‖) := by
  let R := PhysicalTorusOperator L
  let E (X : R) := 1 + ‖X‖
  have hE (X : R) : 1 ≤ E X := le_add_of_nonneg_right (norm_nonneg _)
  have hS : CoefficientEnvelope (fun z (_ : R) ↦ ∑ q ∈ Q, monomial (2 * q) (D q z • (1 : R))) N m ε E := by
    refine .finset_sum hE Q _ fun q hq ↦ .monomial (2 * q) (fun _ ↦ continuous_const) hK 0 hE ?_
    intro z hz _
    simpa only [pow_zero, mul_one] using hD q hq z hz
  simp only [torusMassWardFactor, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum,
    Polynomial.map_monomial, Algebra.algebraMap_eq_smul_one]
  exact (CoefficientEnvelope.const (1 : R[X])).add hE hS

/-- Bounded fixed-cutoff mass derivatives commute with probability
expectation for every continuous operator test. -/
theorem torusMassParametrix_testedExpectation_hasDerivAt (N j : ℕ) (hj : j ≤ N)
    (X : Ω → PhysicalTorusOperator L) (hX : StronglyMeasurable X)
    (hInt : ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖X ω‖) ^ n) P)
    (T : PhysicalTorusOperator L →L[ℂ] ℂ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q)
    (B D : ℕ → ℂ → ℂ) {m : ℂ} {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K)
    (hm : ∀ z ∈ Metric.ball m ε, 0 < z.re)
    (hG : ∀ z ∈ Metric.ball m ε, ‖torusFreeMassResolvent (L := L) z‖ ≤ K)
    (hB : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖(-B q z) • (1 : PhysicalTorusOperator L)‖ ≤ K)
    (hD : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖D q z • (1 : PhysicalTorusOperator L)‖ ≤ K)
    (hDeriv : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, HasDerivAt (B q) (D q z) z) :
    let F (z : ℂ) (ω : Ω) := torusMassParametrix N (X ω) Q B z
    let Z (z : ℂ) := (torusMassWardFactor Q (D · z)).map (algebraMap ℂ (PhysicalTorusOperator L))
    HasDerivAt (fun z ↦ ∫ ω, T ((F z ω).coeff j) ∂P)
      (-(∫ ω, T ((Z m * (F m ω) ^ 2).coeff j) ∂P)) m := by
  intro F Z
  let E (A : PhysicalTorusOperator L) := 1 + ‖A‖
  have hE (A : PhysicalTorusOperator L) : 1 ≤ E A := le_add_of_nonneg_right (norm_nonneg _)
  have hF := torusMassParametrix_coefficientEnvelope N Q B hK hG hB
  have hZ := torusMassWardFactor_coefficientEnvelope (L := L) N Q D hK hD
  have hW := hZ.mul hE (hF.pow hE 2)
  obtain ⟨hFc, c, hc, p, hbF⟩ := hF
  obtain ⟨hWc, d, hd, r, hbW⟩ := hW
  let f (z : ℂ) (ω : Ω) := T ((F z ω).coeff j)
  let f' (z : ℂ) (ω : Ω) := -T ((Z z * (F z ω) ^ 2).coeff j)
  have hfm (z : ℂ) : StronglyMeasurable (f z) := (T.continuous.comp (hFc z j)).comp_stronglyMeasurable hX
  have hdm (z : ℂ) : StronglyMeasurable (f' z) := (T.continuous.comp (hWc z j)).neg.comp_stronglyMeasurable hX
  have hFi : Integrable (f m) P := by
    refine ((hInt p).const_mul (‖T‖ * c)).mono' (hfm m).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    exact (T.le_opNorm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbF m (Metric.mem_ball_self hε) (X ω) j hj) (norm_nonneg _))
  have hdb (ω : Ω) (z : ℂ) (hz : z ∈ Metric.ball m ε) : ‖f' z ω‖ ≤ (‖T‖ * d) * E (X ω) ^ r := by
    rw [show ‖f' z ω‖ = ‖T ((Z z * (F z ω) ^ 2).coeff j)‖ by simp [f'], mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbW z hz (X ω) j hj) (norm_nonneg _))
  have hdF (ω : Ω) (z : ℂ) (hz : z ∈ Metric.ball m ε) : HasDerivAt (fun t ↦ f t ω) (f' z ω) z := by
    have h := torusMassParametrix_coeff_hasDerivAt N j hj (X ω) Q hQ B (D · z) (hm z hz)
      (fun q hq ↦ hDeriv q hq z hz)
    simpa only [f, f', F, Z, map_neg] using T.hasFDerivAt.comp_hasDerivAt z h
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    (.of_forall fun z ↦ (hfm z).aestronglyMeasurable) hFi (hdm m).aestronglyMeasurable
    (.of_forall hdb) ((hInt r).const_mul (‖T‖ * d)) (.of_forall hdF)).2
  simpa only [f, f', integral_neg] using h

/-- Matrix coefficient as a continuous linear observable on physical `L²` operators. -/
def torusOperatorKernelCoeffCLM (k l : Grid 4) : PhysicalTorusOperator L →L[ℂ] ℂ :=
  (innerSL ℂ (torusOperatorMode L k)).comp (ContinuousLinearMap.apply ℂ _ (torusOperatorMode L l))

@[simp] theorem torusOperatorKernelCoeffCLM_apply (k l : Grid 4) (J : PhysicalTorusOperator L) :
    torusOperatorKernelCoeffCLM k l J = torusOperatorKernelCoeff J k l := rfl

/-- Exact numerical susceptibility with the physical Haar-normalized
constant mode and the quadratic coefficient kept before numerical evaluation. -/
def torusSusceptibilityPolynomial (P : Measure Ω) (N : ℕ) (F : Ω → (PhysicalTorusOperator L)[X])
    (m : ℂ) : ℂ[X] :=
  ∑ j ∈ range (N + 1), monomial j (m ^ 2 * ∫ ω, torusOperatorKernelCoeff (((F ω) ^ 2).coeff j) 0 0 ∂P)

theorem torusSusceptibilityPolynomial_coeff {P : Measure Ω} (N j : ℕ) (hj : j ≤ N)
    (F : Ω → (PhysicalTorusOperator L)[X]) (m : ℂ) :
    (torusSusceptibilityPolynomial P N F m).coeff j =
      m ^ 2 * ∫ ω, torusOperatorKernelCoeff (((F ω) ^ 2).coeff j) 0 0 ∂P := by
  classical
  rw [torusSusceptibilityPolynomial, finset_sum_coeff, Finset.sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp [coeff_monomial]
  · intro k _ hkj
    simp only [coeff_monomial, if_neg hkj]

/-- Finite Ward convolution from exact terminal normalization on the
mass neighborhood. The tested expectation and its derivative use the
physical operator coefficients on each sample. -/
theorem torusMassWard_coeff (N j : ℕ) (hj : j ≤ N) (X : Ω → PhysicalTorusOperator L)
    (hX : StronglyMeasurable X) (hInt : ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖X ω‖) ^ n) P)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (B D : ℕ → ℂ → ℂ) {m : ℂ} {ε K : ℝ}
    (hε : 0 < ε) (hK : 1 ≤ K) (hm : ∀ z ∈ Metric.ball m ε, 0 < z.re)
    (hG : ∀ z ∈ Metric.ball m ε, ‖torusFreeMassResolvent (L := L) z‖ ≤ K)
    (hB : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖(-B q z) • (1 : PhysicalTorusOperator L)‖ ≤ K)
    (hD : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖D q z • (1 : PhysicalTorusOperator L)‖ ≤ K)
    (hDeriv : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, HasDerivAt (B q) (D q z) z)
    (hNorm : ∀ z ∈ Metric.ball m ε,
      (∫ ω, torusOperatorKernelCoeff ((torusMassParametrix N (X ω) Q B z).coeff j) 0 0 ∂P) =
        if j = 0 then z⁻¹ else 0) :
    let F (ω : Ω) := torusMassParametrix N (X ω) Q B m
    let Z := torusMassWardFactor Q (D · m)
    (Z * torusSusceptibilityPolynomial P N F m).coeff j = (1 : ℂ[X]).coeff j := by
  intro F Z
  let T := torusOperatorKernelCoeffCLM (L := L) 0 0
  let A (ω : Ω) := (F ω) ^ 2
  have hm₀ : m ≠ 0 := by
    intro h
    have hPos := hm m (Metric.mem_ball_self hε)
    simp only [h, Complex.zero_re, lt_self_iff_false] at hPos
  have h := torusMassParametrix_testedExpectation_hasDerivAt N j hj X hX hInt T Q hQ B D hε hK hm hG hB hD hDeriv
  dsimp only at h
  have hd : HasDerivAt (fun z : ℂ ↦ if j = 0 then z⁻¹ else 0)
      (if j = 0 then -(m ^ 2)⁻¹ else 0) m := by
    by_cases hjz : j = 0
    · simpa only [if_pos hjz, div_eq_mul_inv, neg_one_mul, mul_one, id_eq] using (hasDerivAt_id m).inv hm₀
    · simpa only [if_neg hjz] using (hasDerivAt_const m (0 : ℂ))
  have hEq : (fun z ↦ ∫ ω, T ((torusMassParametrix N (X ω) Q B z).coeff j) ∂P) =ᶠ[𝓝 m]
      fun z ↦ if j = 0 then z⁻¹ else 0 := by
    filter_upwards [Metric.ball_mem_nhds m hε] with z hz
    exact hNorm z hz
  have hDerivEq := h.unique (hd.congr_of_eventuallyEq hEq)
  have hMult (ω : Ω) :
      T ((Z.map (algebraMap ℂ (PhysicalTorusOperator L)) * A ω).coeff j) =
        ∑ p ∈ antidiagonal j, Z.coeff p.1 * T ((A ω).coeff p.2) := by
    simp only [coeff_mul, coeff_map, map_sum, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
      one_mul, map_smul, smul_eq_mul]
  have hA := (torusMassParametrix_coefficientEnvelope N Q B hK hG hB).pow
    (fun Y ↦ le_add_of_nonneg_right (norm_nonneg Y)) 2
  obtain ⟨hAc, c, _, d, hc⟩ := hA
  have hAI (k : ℕ) (hk : k ≤ N) : Integrable (fun ω ↦ T ((A ω).coeff k)) P := by
    refine ((hInt d).const_mul (‖T‖ * c)).mono'
      ((T.continuous.comp (hAc m k)).comp_stronglyMeasurable hX).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    refine (T.le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc m (Metric.mem_ball_self hε) (X ω) k hk) (norm_nonneg _)
  have hConv : (Z * torusSusceptibilityPolynomial P N F m).coeff j =
      m ^ 2 * ∫ ω, T ((Z.map (algebraMap ℂ (PhysicalTorusOperator L)) * A ω).coeff j) ∂P := by
    simp_rw [hMult]
    rw [coeff_mul, integral_finset_sum _ (fun p hp ↦ (hAI p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)).const_mul _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [torusSusceptibilityPolynomial_coeff N _ (by have := Finset.mem_antidiagonal.mp hp; omega), integral_const_mul]
    dsimp only [T, A, torusOperatorKernelCoeffCLM_apply]
    ring
  rw [hConv]
  have he : -(∫ ω, T ((Z.map (algebraMap ℂ (PhysicalTorusOperator L)) * A ω).coeff j) ∂P) =
      if j = 0 then -(m ^ 2)⁻¹ else 0 := hDerivEq
  by_cases hjz : j = 0
  · rw [if_pos hjz] at he
    rw [neg_inj.mp he, mul_inv_cancel₀ (pow_ne_zero _ hm₀), hjz, coeff_one_zero]
  · rw [if_neg hjz, neg_eq_zero] at he
    simp only [he, mul_zero, coeff_one, if_neg hjz]

end PAM4D
