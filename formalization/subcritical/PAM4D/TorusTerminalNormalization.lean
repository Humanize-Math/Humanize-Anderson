import PAM4D.TaggedParametrixFourier
import PAM4D.TerminalMeanStationarity
import PAM4D.StochasticTerminalBare
import PAM4D.TorusMassWardExpectation

/-!
# Actual terminal normalization in the numerical constant mode
-/

open Filter MeasureTheory Polynomial
open scoped BigOperators ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def torusContinuousIntegral : C(T, ℂ) →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ 0).comp (uvBoundedConvolution volume (taggedStochasticCharacter4 L 0)
    (taggedStochasticCharacter4_integrable L 0))

theorem torusContinuousIntegral_apply (f : C(T, ℂ)) : torusContinuousIntegral f = ∫ y, f y := by
  simpa only [torusContinuousIntegral, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
    neg_zero, taggedStochasticCharacter4_zero, one_mul] using
    (taggedStochasticCharacter4_convolution_at_zero L 0 f)

theorem angledResolventHeat4_measurable {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) :
    Measurable (angledResolventHeat4 L u m) := by
  have h : StronglyMeasurable (fun p : T × ℝ ↦ angledHeatPathIntegrand4 L u m p.2 p.1) :=
    ((angledHeatPathIntegrand4_joint_measurable L hu huRe m).comp measurable_swap).stronglyMeasurable
  exact (h.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))).measurable

set_option maxHeartbeats 650000 in
/-- Normalization at the single anchored point forces the integrated
terminal mean to vanish. Stationarity is proved from the actual noise law. -/
theorem torusTerminalVertex_integrated_mean_zero (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAm : StronglyMeasurable A) (hMom : ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ n) P)
    (K : T → ℂ) (hK : Measurable K) (hi : Integrable K) (N d : ℕ) (g : ℝ) (hd : d ≤ N) (hd₁ : 0 < d) :
    let K₀ := uvBoundedConvolution volume K hi
    let Q := stochasticNormalizedBarePolynomial A hAm hMom (0 : T) N K₀ g
    let V (ω : Ω) := (finiteVertex (N + 1) (uvBoundedPotential (A ω) (monomial 1 (g : ℂ)) Q) (C K₀)).coeff d
    (∫ ω, (∫ y, V ω (1 : C(T, ℂ)) y) ∂P) = 0 := by
  intro K₀ Q V
  let F (ω : Ω) := V ω (1 : C(T, ℂ))
  let E : (C(T, ℂ) →L[ℂ] C(T, ℂ)) →L[ℂ] C(T, ℂ) :=
    ContinuousLinearMap.apply ℂ C(T, ℂ) (1 : C(T, ℂ))
  have hEnv := uvBoundedVertexCoefficient_local_envelope (monomial 1 (g : ℂ)) Q N
    (fun _ ↦ K₀) (fun _ ↦ 0) (s := 0) (ε := 1) (k := 1 + ‖K₀‖) (h := 1)
    (le_add_of_nonneg_right (norm_nonneg _)) le_rfl (fun _ _ ↦ le_add_of_nonneg_left zero_le_one)
    (fun _ _ ↦ by simp)
  obtain ⟨c, hc, p, hb⟩ := hEnv.2
  have hVm : StronglyMeasurable V := (hEnv.1 0 d).1.comp_stronglyMeasurable hAm
  have hFi : Integrable F P := by
    have hF : StronglyMeasurable F := E.continuous.comp_stronglyMeasurable hVm
    have hDom : Integrable (fun ω ↦ c * (1 + ‖A ω‖) ^ p) P := (hMom p).const_mul c
    refine hDom.mono' (f := F) hF.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hBound : ‖F ω‖ ≤ ‖V ω‖ := by simpa only [F, norm_one, mul_one] using (V ω).le_opNorm (1 : C(T, ℂ))
    exact hBound.trans (hb 0 (Metric.mem_ball_self zero_lt_one) (A ω) d hd).1
  have hAnchor : (∫ ω, F ω 0 ∂P) = 0 := stochasticNormalizedBarePolynomial_terminal A hAm hMom 0 N K₀ g hd hd₁
  have hZero : (∫ ω, F ω ∂P) = 0 := by
    ext y
    change (ContinuousMap.evalCLM ℂ y) (∫ ω, F ω ∂P) = 0
    rw [← (ContinuousMap.evalCLM ℂ y).integral_comp_comm hFi]
    exact (uvTerminalVertex_whiteMean_stationary W hφ hM ξ hξ hV A hA hAm hMom K hK hi
      (monomial 1 (g : ℂ)) Q N d y).trans hAnchor
  change (∫ ω, (∫ y, F ω y) ∂P) = 0
  simp_rw [← torusContinuousIntegral_apply]
  rw [torusContinuousIntegral.integral_comp_comm hFi, hZero, map_zero]

/-- The positive-degree Hilbert constant modes of the actual finite
parametrix vanish under the same point normalization. -/
theorem torusNumericalParametrix_expected_constantMode_pos (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAm : StronglyMeasurable A) (hMom : ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ n) P)
    {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m * u).re) (hm : 0 < m.re)
    (N d : ℕ) (g : ℝ) (hd : d ≤ N) (hd₁ : 0 < d)
    (Q : Finset ℕ) (B : ℕ → ℂ)
    (hQ : (∑ q ∈ Q, monomial (2 * q) (B q)) = stochasticNormalizedBarePolynomial A hAm hMom
      (0 : T) N (angledConvolutionResolvent4 L hu huRe m hmu) g) :
    (∫ ω, torusOperatorKernelCoeff ((torusParametrixPolynomial (N + 1) (torusFreeResolvent m hm)
      (torusPotentialPolynomial (torusMultiplication ((g : ℂ) • A ω)) Q
        (fun q ↦ algebraMap ℂ (PhysicalTorusOperator L) (B q)))).coeff d) 0 0 ∂P) = 0 := by
  have hTest (ω : Ω) := torusParametrix_terminalFourier (N + 1) d hd₁ hu huRe hmu hm (A ω) (g : ℂ) Q B 0 0
  simp only [neg_zero, taggedStochasticCharacter4_zero, one_mul, hQ, show taggedStochasticCharacter4 L 0 = (1 : C(T, ℂ)) from
    ContinuousMap.ext fun x ↦ taggedStochasticCharacter4_zero L x] at hTest
  simp_rw [hTest, ContinuousMap.one_apply, one_mul, integral_const_mul]
  have hZero := torusTerminalVertex_integrated_mean_zero W hφ hM ξ hξ hV A hA hAm hMom
    (angledResolventHeat4 L u m) (angledResolventHeat4_measurable hu huRe)
    (angledResolventHeat4_integrable L hu huRe m hmu) N d g hd hd₁
  exact mul_eq_zero_of_right _ hZero

theorem torusParametrix_coeff_zero (N : ℕ) (X G : PhysicalTorusOperator L)
    (Q : Finset ℕ) (B : ℕ → PhysicalTorusOperator L) (hQ : ∀ q ∈ Q, 0 < q) :
    (torusParametrixPolynomial N G (torusPotentialPolynomial X Q B)).coeff 0 = G := by
  rw [torusParametrixPolynomial_eq, coeff_add, coeff_mul_C, coeff_C_mul, coeff_C_zero]
  have h := torusPotentialPolynomial_vanishesBelow X Q B hQ 0 (by decide : 0 < 1)
  simp only [finiteVertex, mul_coeff_zero, h, mul_zero, zero_mul, add_zero]

theorem torusFreeResolvent_constantMode (m : ℂ) (hm : 0 < m.re) :
    torusOperatorKernelCoeff (torusFreeResolvent (L := L) m hm) 0 0 = m⁻¹ := by
  rw [torusOperatorKernelCoeff, torusFreeResolvent_mode, inner_smul_right]
  have hInner := (orthonormal_iff_ite.mp (torusOperatorMode_orthonormal L)) 0 0
  rw [if_pos rfl] at hInner
  rw [hInner, mul_one]
  simp [torusFreeResolventSymbol, periodicFrequency, squareSum, gridPoint]

/-- The mean numerical constant mode is exactly the free one in degree
zero and exactly zero in each positive retained degree. -/
theorem torusMassParametrix_expected_constantMode (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAm : StronglyMeasurable A) (hMom : ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ n) P)
    {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m * u).re) (hm : 0 < m.re)
    (N d : ℕ) (g : ℝ) (hd : d ≤ N) (Q : Finset ℕ) (hQpos : ∀ q ∈ Q, 0 < q) (B : ℕ → ℂ → ℂ)
    (hQ : (∑ q ∈ Q, monomial (2 * q) (B q m)) = stochasticNormalizedBarePolynomial A hAm hMom
      (0 : T) N (angledConvolutionResolvent4 L hu huRe m hmu) g) :
    (∫ ω, torusOperatorKernelCoeff ((torusMassParametrix (N + 1)
      (torusMultiplication ((g : ℂ) • A ω)) Q B m).coeff d) 0 0 ∂P) =
      if d = 0 then m⁻¹ else 0 := by
  simp only [torusMassParametrix, torusFreeMassResolvent, dif_pos hm]
  by_cases hd0 : d = 0
  · subst d
    simp only [torusParametrix_coeff_zero _ _ _ _ _ hQpos, torusFreeResolvent_constantMode, integral_const,
      MeasureTheory.measureReal_univ_eq_one, one_smul, if_true]
  · rw [if_neg hd0]
    exact torusNumericalParametrix_expected_constantMode_pos W hφ hM ξ hξ hV A hA hAm hMom
      hu huRe hmu hm N d g hd (Nat.pos_of_ne_zero hd0) Q (B · m) hQ

end PAM4D
