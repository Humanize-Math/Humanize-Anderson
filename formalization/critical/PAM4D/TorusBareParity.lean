import PAM4D.TorusTerminalNormalization

/-!
# Parity of the actual terminal normalization
-/

open Filter Function Finset MeasureTheory Polynomial
open scoped BigOperators ContinuousMap Polynomial

noncomputable section
namespace PAM4D

theorem uvRealWickSum_odd_zero {I : Type*} [LinearOrder I] (c : I → I → ℝ) (S : Finset I)
    (hOdd : Odd S.card) : uvRealWickSum c S = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hS : S.Nonempty := Finset.card_pos.mp (by obtain ⟨q, hq⟩ := hOdd; omega)
    let i := S.min' hS
    have hi : i ∈ S := Finset.min'_mem _ _
    rw [uvRealWickSum, dif_pos hS]
    apply Finset.sum_eq_zero
    intro j _
    have hLess : (S.erase i).erase j.1 ⊂ S :=
      (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hi)
    have hj : j.1 ∈ S.erase i := j.2
    have hCard := Finset.card_erase_of_mem hj
    rw [Finset.card_erase_of_mem hi] at hCard
    have hSmallOdd : Odd ((S.erase i).erase j.1).card := by
      obtain ⟨q, hq⟩ := hOdd
      have hCardPos : 0 < (S.erase i).card := Finset.card_pos.mpr ⟨j.1, hj⟩
      have hHead := Finset.card_erase_of_mem hi
      refine ⟨q - 1, ?_⟩
      omega
    rw [ih _ hLess hSmallOdd, mul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

local instance : (volume : Measure T).IsNegInvariant := torusProductVolume_isNegInvariant

attribute [local instance] noisePolynomialAlgebraRing

private theorem terminalIntegratedWord_integrable_mean (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (K : T → ℂ) (hK : Measurable K) (hi : Integrable K) (n : ℕ) (w : Fin (n + 1) → Bool) :
    let amp := uvOrderedChainKernel (fun _ ↦ 1) K n 0
    let F (ω : Ω) := ∫ q : Fin (n + 1) → T, amp q * ∏ i ∈ uvGaussianPositions w, A ω (q i)
    Integrable F P ∧ (Odd (uvGaussianPositions w).card → (∫ ω, F ω ∂P) = 0) := by
  intro amp F
  let Z := Fin (n + 1) → T
  let S := uvGaussianPositions w
  let f (ω : Ω) := ∫ q : Z, amp q * ((∏ i ∈ S, ξ (q i) ω : ℝ) : ℂ)
  have hAmp : Measurable amp := (uvOrderedChainKernel_measurable (fun _ ↦ 1) K measurable_const hK n).comp
    (measurable_const.prodMk measurable_id)
  have hAmpI : Integrable amp (volume : Measure Z) := by
    rw [volume_pi]
    exact (uvOrderedChainKernel_integrable_mass volume (fun _ ↦ 1) K measurable_const hK (integrable_const _) hi n 0).1
  have hWick := diagramMollified_path_Wick_fubini (I := Fin (n + 1)) (volume : Measure Z) W hφ hM ξ hξ hV
    (fun i q ↦ q i) (fun i ↦ measurable_pi_apply i) S amp hAmp hAmpI
  have he : f =ᵐ[P] F := by
    filter_upwards [hA] with ω hω
    exact integral_congr_ae (.of_forall fun q ↦ by simp only [f, F, S, Complex.ofReal_prod, hω])
  refine ⟨hWick.1.integral_prod_right.congr he, fun hOdd ↦ ?_⟩
  rw [← integral_congr_ae he, show (∫ ω, f ω ∂P) = _ from hWick.2]
  simp only [uvRealWickSum_odd_zero _ S hOdd, Complex.ofReal_zero, mul_zero, integral_zero]

set_option maxHeartbeats 650000 in
/-- The integrated expectation of each kernel coefficient is invariant
under reversing the linear white-noise coefficient. -/
theorem uvTerminalVertex_integrated_mean_noiseSign (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (K : T → ℂ) (hK : Measurable K) (hi : Integrable K) (G Q : ℂ[X]) (N d : ℕ) :
    let F (G₀ : ℂ[X]) (ω : Ω) := finiteVertex (N + 1) (uvBoundedPotential (A ω) G₀ Q)
      (C (uvBoundedConvolution volume K hi))
    (∫ ω, (∫ x, ((F (-G) ω).coeff d (1 : C(T, ℂ))) x) ∂P) =
      ∫ ω, (∫ x, ((F G ω).coeff d (1 : C(T, ℂ))) x) ∂P := by
  intro F
  let f (n : ℕ) (w : Fin (n + 1) → Bool) (ω : Ω) := ∫ q : Fin (n + 1) → T,
    uvOrderedChainKernel (fun _ ↦ 1) K n 0 q * ∏ i ∈ uvGaussianPositions w, A ω (q i)
  let c (G₀ : ℂ[X]) (n : ℕ) (w : Fin (n + 1) → Bool) :=
    (G₀ ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount n w).coeff d
  have hWord (n : ℕ) (w : Fin (n + 1) → Bool) :=
    terminalIntegratedWord_integrable_mean W hφ hM ξ hξ hV A hA K hK hi n w
  have hI (G₀ : ℂ[X]) (n : ℕ) (w : Fin (n + 1) → Bool) : Integrable (fun ω ↦ c G₀ n w * f n w ω) P :=
    (hWord n w).1.const_mul _
  dsimp only [F]
  simp_rw [uvTerminalVertex_integrated_word K hK hi]
  change (∫ ω, ∑ n ∈ range (N + 1), ∑ w : Fin (n + 1) → Bool, c (-G) n w * f n w ω ∂P) =
      ∫ ω, ∑ n ∈ range (N + 1), ∑ w : Fin (n + 1) → Bool, c G n w * f n w ω ∂P
  rw [integral_finset_sum _ (fun n _ ↦ integrable_finset_sum _ (fun w _ ↦ hI (-G) n w)),
    integral_finset_sum _ (fun n _ ↦ integrable_finset_sum _ (fun w _ ↦ hI G n w))]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_finset_sum _ (fun w _ ↦ hI (-G) n w), integral_finset_sum _ (fun w _ ↦ hI G n w)]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_const_mul, integral_const_mul]
  rcases Nat.even_or_odd (uvGaussianPositions w).card with he | ho
  · simp only [c, he.neg_pow]
  · have hh : (∫ ω, f n w ω ∂P) = 0 := (hWord n w).2 ho
    rw [hh, mul_zero, mul_zero]

omit [IsProbabilityMeasure P] in
private theorem integratedTerminalVertex_integrable (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (K : C(T, ℂ) →L[ℂ] C(T, ℂ)) (G Q : ℂ[X]) (N d : ℕ) (hd : d ≤ N) :
    Integrable (fun ω ↦ ∫ x, ((finiteVertex (N + 1) (uvBoundedPotential (A ω) G Q) (C K)).coeff d
      (1 : C(T, ℂ))) x) P := by
  let E : (C(T, ℂ) →L[ℂ] C(T, ℂ)) →L[ℂ] ℂ :=
    torusContinuousIntegral.comp (ContinuousLinearMap.apply ℂ C(T, ℂ) (1 : C(T, ℂ)))
  have hEnv := uvBoundedVertexCoefficient_local_envelope G Q N (fun _ ↦ K) (fun _ ↦ 0)
    (s := 0) (ε := 1) (k := 1 + ‖K‖) (h := 1) (le_add_of_nonneg_right (norm_nonneg _)) le_rfl
    (fun _ _ ↦ le_add_of_nonneg_left zero_le_one) (fun _ _ ↦ by simp)
  obtain ⟨c, _, p, hb⟩ := hEnv.2
  simp_rw [← torusContinuousIntegral_apply]
  let F (ω : Ω) := (finiteVertex (N + 1) (uvBoundedPotential (A ω) G Q) (C K)).coeff d
  change Integrable (fun ω ↦ E (F ω)) P
  have hCont : StronglyMeasurable F := (hEnv.1 0 d).1.comp_stronglyMeasurable hA
  have hDom : Integrable (fun ω ↦ (‖E‖ * c) * (1 + ‖A ω‖) ^ p) P := (hMom p).const_mul _
  refine hDom.mono' (f := fun ω ↦ E (F ω)) (E.continuous.comp_stronglyMeasurable hCont).aestronglyMeasurable ?_
  exact .of_forall fun ω ↦ (E.le_opNorm _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb 0 (Metric.mem_ball_self zero_lt_one) (A ω) d hd).1 (norm_nonneg _))

set_option maxHeartbeats 850000 in
/-- Equality of every integrated terminal expectation through degree `N`
determines the bare scalar coefficients through that degree. -/
theorem stochasticTerminalBare_unique (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (K : C(T, ℂ) →L[ℂ] C(T, ℂ)) (G Q₁ Q₂ : ℂ[X]) (N : ℕ)
    (hG : G.coeff 0 = 0) (hQ₁ : Q₁.coeff 0 = 0) (hQ₂ : Q₂.coeff 0 = 0)
    (hNorm : ∀ d ≤ N, 0 < d →
      (∫ ω, (∫ x, ((finiteVertex (N + 1) (uvBoundedPotential (A ω) G Q₁) (C K)).coeff d
        (1 : C(T, ℂ))) x) ∂P) =
        ∫ ω, (∫ x, ((finiteVertex (N + 1) (uvBoundedPotential (A ω) G Q₂) (C K)).coeff d
          (1 : C(T, ℂ))) x) ∂P) :
    ∀ d ≤ N, Q₁.coeff d = Q₂.coeff d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases h0 : d = 0
    · rw [h0, hQ₁, hQ₂]
    let U₁ (ω : Ω) := uvBoundedPotential (A ω) G Q₁
    let U₂ (ω : Ω) := uvBoundedPotential (A ω) G Q₂
    let V₁ (ω : Ω) := finiteVertex (N + 1) (U₁ ω) (C K)
    let V₂ (ω : Ω) := finiteVertex (N + 1) (U₂ ω) (C K)
    let R := C(T, ℂ) →L[ℂ] C(T, ℂ)
    have hU₀ (Q : ℂ[X]) (hQ : Q.coeff 0 = 0) (ω : Ω) :
        VanishesBelow 1 (uvBoundedPotential (A ω) G Q) := by
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      simp [uvBoundedPotential, coeff_add, coeff_C_mul, coeff_map, coeff_neg, hQ, hG]
    have hDiff (ω : Ω) (k : ℕ) :
        (U₁ ω - U₂ ω).coeff k = algebraMap ℂ R (Q₂.coeff k - Q₁.coeff k) := by
      simp only [U₁, U₂, uvBoundedPotential, coeff_sub, coeff_add, coeff_C_mul, coeff_map, coeff_neg,
        map_sub, map_neg]
      abel
    have hBelow (ω : Ω) : VanishesBelow d (U₁ ω - U₂ ω) := by
      intro k hk
      rw [hDiff, ih k hk (hk.le.trans hd), sub_self, map_zero]
    have hCoeff (ω : Ω) : (V₁ ω).coeff d - (V₂ ω).coeff d = algebraMap ℂ R (Q₂.coeff d - Q₁.coeff d) := by
      exact (coeff_finiteVertex_sub_eq_coeff_sub (K := C K) (N := N)
        (hU₀ Q₁ hQ₁ ω) (hU₀ Q₂ hQ₂ ω) (hBelow ω) le_rfl).trans (hDiff ω d)
    let E : R →L[ℂ] ℂ := torusContinuousIntegral.comp (ContinuousLinearMap.apply ℂ C(T, ℂ) (1 : C(T, ℂ)))
    have hTest (ω : Ω) : E ((V₁ ω).coeff d) - E ((V₂ ω).coeff d) = ((L ^ 4 : ℝ) : ℂ) * (Q₂.coeff d - Q₁.coeff d) := by
      rw [← map_sub, hCoeff, Algebra.algebraMap_eq_smul_one, map_smul]
      have hVol : E 1 = ((L ^ 4 : ℝ) : ℂ) := by
        change torusContinuousIntegral (1 : C(T, ℂ)) = _
        simp only [torusContinuousIntegral_apply, ContinuousMap.one_apply, integral_const, Complex.real_smul, mul_one,
          Measure.real_def, torusVolume4, ENNReal.toReal_ofReal (pow_nonneg (Fact.out : 0 < L).le 4)]
      rw [hVol, smul_eq_mul, mul_comm]
    have hI₁ : Integrable (fun ω ↦ E ((V₁ ω).coeff d)) P := by
      simp only [E, V₁, U₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, torusContinuousIntegral_apply]
      exact integratedTerminalVertex_integrable A hA hMom K G Q₁ N d hd
    have hI₂ : Integrable (fun ω ↦ E ((V₂ ω).coeff d)) P := by
      simp only [E, V₂, U₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, torusContinuousIntegral_apply]
      exact integratedTerminalVertex_integrable A hA hMom K G Q₂ N d hd
    have hEq : (∫ ω, E ((V₁ ω).coeff d) ∂P) = ∫ ω, E ((V₂ ω).coeff d) ∂P := by
      simpa only [E, V₁, V₂, U₁, U₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        torusContinuousIntegral_apply] using hNorm d hd (Nat.pos_of_ne_zero h0)
    have hz : ((L ^ 4 : ℝ) : ℂ) * (Q₂.coeff d - Q₁.coeff d) = 0 := by
      have h := integral_congr_ae (μ := P) (Filter.Eventually.of_forall hTest)
      rw [integral_sub hI₁ hI₂, hEq, sub_self, integral_const, measureReal_univ_eq_one, one_smul] at h
      exact h.symm
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast pow_ne_zero 4 (Fact.out : 0 < L).ne'))).symm

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 750000 in
theorem stochasticNormalizedBarePolynomial_coeff_zero (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (K : C(T, ℂ) →L[ℂ] C(T, ℂ)) (N : ℕ) (g : ℝ) :
    (stochasticNormalizedBarePolynomial A hA hMom 0 N K g).coeff 0 = 0 := by
  let M := noisePolynomialZeroMode A hMom (0 : T)
  let J := noisePolynomialScalarLinear A
  let K₀ := noisePolynomialPropagator A K
  let U := noisePolynomialLinearPotential A hA g
  have hU : VanishesBelow (R := NoisePolynomialAlgebra A) 1 U := by
    intro d hd
    change (monomial 1 (g • noisePolynomialMultiplier A hA)).coeff d = 0
    rw [coeff_monomial_of_ne _ (Nat.ne_of_gt hd)]
  change (normalizedBarePolynomial M J N K₀ U).coeff 0 = 0
  exact normalizedBarePolynomial_coeff_zero M J (noisePolynomialZeroMode_scalar A hMom 0) K₀ U hU N

set_option maxHeartbeats 850000 in
/-- The microscopic terminal counterterm has no odd coefficients. Wick
parity gives equality of the tested means under reversal of the noise
coupling, so uniqueness and exact homogeneity give the vanishing. -/
theorem stochasticNormalizedBarePolynomial_odd_coeff_zero (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAm : StronglyMeasurable A) (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (K : T → ℂ) (hK : Measurable K) (hi : Integrable K) (N d : ℕ) (g : ℝ)
    (hd : d ≤ N) (hOdd : Odd d) :
    (stochasticNormalizedBarePolynomial A hAm hMom (0 : T) N (uvBoundedConvolution volume K hi) g).coeff d = 0 := by
  let K₀ := uvBoundedConvolution volume K hi
  let Q₁ := stochasticNormalizedBarePolynomial A hAm hMom (0 : T) N K₀ (-g)
  let Q₂ := stochasticNormalizedBarePolynomial A hAm hMom (0 : T) N K₀ g
  have hQ (v : ℝ) : (stochasticNormalizedBarePolynomial A hAm hMom (0 : T) N K₀ v).coeff 0 = 0 :=
    stochasticNormalizedBarePolynomial_coeff_zero A hAm hMom K₀ N v
  have hNeg : monomial 1 ((-g : ℝ) : ℂ) = -monomial 1 (g : ℂ) := by simp
  have he := stochasticTerminalBare_unique A hAm hMom K₀ (monomial 1 ((-g : ℝ) : ℂ)) Q₁ Q₂ N
    (by simp) (hQ (-g)) (hQ g) (fun j hj hj₀ ↦ ?_) d hd
  · have hs := stochasticNormalizedBarePolynomial_rescale_coeff A hAm hMom (0 : T) N K₀ g (-1) hd
    have hSign : Q₁.coeff d = -(Q₂.coeff d) := by
      simpa only [Q₁, Q₂, neg_mul, one_mul, hOdd.neg_one_pow, neg_one_smul] using hs
    change Q₂.coeff d = 0
    rw [hSign] at he
    linear_combination -(1 / 2 : ℂ) * he
  · have h₁ := torusTerminalVertex_integrated_mean_zero W hφ hM ξ hξ hV A hA hAm hMom K hK hi N j (-g) hj hj₀
    have h₂ := torusTerminalVertex_integrated_mean_zero W hφ hM ξ hξ hV A hA hAm hMom K hK hi N j g hj hj₀
    have h := uvTerminalVertex_integrated_mean_noiseSign W hφ hM ξ hξ hV A hA K hK hi (monomial 1 (g : ℂ)) Q₂ N j
    dsimp only at h₁ h₂ h
    rw [hNeg]
    rw [hNeg] at h₁
    exact h₁.trans (h.trans h₂).symm

set_option synthInstance.maxHeartbeats 150000 in
theorem stochasticNormalizedBarePolynomial_coeff_above (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (K : C(T, ℂ) →L[ℂ] C(T, ℂ)) (N d : ℕ) (g : ℝ) (hd : N < d) :
    (stochasticNormalizedBarePolynomial A hA hMom 0 N K g).coeff d = 0 := by
  rw [stochasticNormalizedBarePolynomial, normalizedBarePolynomial, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  apply coeff_monomial_of_ne
  have hik := Finset.mem_range.mp hi
  omega

/-- The retained microscopic bare polynomial consists exactly of the
positive even coefficients used by the numerical parametrix. -/
theorem stochasticNormalizedBarePolynomial_eq_even_sum (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAm : StronglyMeasurable A) (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (K : T → ℂ) (hK : Measurable K) (hi : Integrable K) (N : ℕ) (g : ℝ) :
    let b := stochasticNormalizedBarePolynomial A hAm hMom (0 : T) N (uvBoundedConvolution volume K hi) g
    b = ∑ q ∈ (range (N / 2 + 1)).erase 0, monomial (2 * q) (b.coeff (2 * q)) := by
  intro b
  let S := (range (N / 2 + 1)).erase (0 : ℕ)
  apply Polynomial.ext
  intro d
  change b.coeff d = (∑ q ∈ S, monomial (2 * q) (b.coeff (2 * q))).coeff d
  rw [finset_sum_coeff]
  have hS (q : ℕ) : q ∈ S ↔ 0 < q ∧ 2 * q ≤ N := by
    simp only [S, Finset.mem_erase, Finset.mem_range]
    omega
  by_cases h : ∃ q ∈ S, 2 * q = d
  · obtain ⟨q, hq, rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem q hq]
    · simp
    · intro r hr hrq
      exact coeff_monomial_of_ne _ (by omega)
  · have hSum : (∑ q ∈ S, (monomial (2 * q) (b.coeff (2 * q))).coeff d) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact coeff_monomial_of_ne _ (fun hqd ↦ h ⟨q, hq, hqd⟩)
    rw [hSum]
    by_cases h0 : d = 0
    · subst d
      exact stochasticNormalizedBarePolynomial_coeff_zero A hAm hMom _ N g
    by_cases hN : N < d
    · exact stochasticNormalizedBarePolynomial_coeff_above A hAm hMom _ N d g hN
    rcases Nat.even_or_odd d with he | ho
    · obtain ⟨q, hq⟩ := he
      exact (h ⟨q, (hS q).2 (by omega), by omega⟩).elim
    · exact stochasticNormalizedBarePolynomial_odd_coeff_zero W hφ hM ξ hξ hV A hA hAm hMom K hK hi N d g (Nat.le_of_not_gt hN) ho

end PAM4D
