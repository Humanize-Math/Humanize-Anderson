import PAM4D.UVOrderedPathIntegral
import PAM4D.DiagramFubini
import PAM4D.WickComponents

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators ENNReal ContinuousMap Polynomial

noncomputable section

namespace PAM4D

/-- Deterministic part of a heat-smoothed ordered chain with `n` propagators.
    The insertion points are read from the left exterior endpoint to the right. -/
def uvPhysicalChainHeatAmplitude4 (L : ℝ) [Fact (0 < L)] (u m : ℂ) (δ : ℝ)
    (x z : PAMTorus L) (n : ℕ) (q : Fin (n + 1) → PAMTorus L) : ℂ :=
  ((compactTorusHeat4 L δ (x - q 0) : ℂ) *
    ∏ j : Fin n, angledHeatPath4 L u m 1 (q j.castSucc - q j.succ)) *
      (compactTorusHeat4 L δ (z - q (Fin.last n)) : ℂ)

private theorem uvPhysicalHeatPathHeat_integrable {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ) :
    Integrable (fun y => (compactTorusHeat4 L δ y : ℂ)) := by
  by_contra hn
  have h : (∫ y, (compactTorusHeat4 L δ y : ℂ)) = 1 := by
    rw [integral_complex_ofReal, compactTorusHeat4_mass L hδ, Complex.ofReal_one]
  exact zero_ne_one (by simpa only [integral_undef hn] using h)

private theorem uvPhysicalPathHaar_negInvariant (L : ℝ) [Fact (0 < L)] :
    (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

theorem uvPhysicalChainHeatAmplitude4_measurable (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (δ : ℝ) (x z : PAMTorus L) (n : ℕ) :
    Measurable (uvPhysicalChainHeatAmplitude4 L u m δ x z n) := by
  let H (y : PAMTorus L) := (compactTorusHeat4 L δ y : ℂ)
  let K := angledHeatPath4 L u m 1
  have hH : Measurable H := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L δ)
  have hK : Measurable K := angledHeatPath4_measurable L hu huRe m 1
  exact ((hH.comp (measurable_const.sub (measurable_pi_apply 0))).mul
    (Finset.measurable_prod _ fun j _ => hK.comp
      ((measurable_pi_apply j.castSucc).sub (measurable_pi_apply j.succ)))).mul
    (hH.comp (measurable_const.sub (measurable_pi_apply (Fin.last n))))

theorem uvPhysicalChainHeatAmplitude4_integrable (L : ℝ) [hL : Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ) (x z : PAMTorus L) (n : ℕ) :
    Integrable (uvPhysicalChainHeatAmplitude4 L u m δ x z n) := by
  letI := uvPhysicalPathHaar_negInvariant L
  let H (y : PAMTorus L) := (compactTorusHeat4 L δ y : ℂ)
  let K := angledHeatPath4 L u m 1
  have hH : Measurable H := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L δ)
  have hK : Measurable K := angledHeatPath4_measurable L hu huRe m 1
  have hHI : Integrable H := uvPhysicalHeatPathHeat_integrable hδ
  have hKI : Integrable K := angledHeatPath4_integrable L hu huRe m 1
  have hVor := (uvOrderedChainKernel_integrable_mass (volume : Measure (PAMTorus L)) H K hH hK hHI hKI n x).1
  rw [← volume_pi] at hVor
  obtain ⟨C, hC, hBound⟩ := periodHeat4Real_uniform
  let D := C * (δ⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hHBound (y : PAMTorus L) : ‖H y‖ ≤ D := by
    change ‖(compactTorusHeat4 L δ y : ℂ)‖ ≤ D
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 L δ y from periodHeat4Real_nonneg _ _ _)]
    exact hBound hL.out hδ _
  refine (hVor.norm.mul_const D).mono'
    (uvPhysicalChainHeatAmplitude4_measurable L hu huRe m δ x z n).aestronglyMeasurable
    (.of_forall fun q => ?_)
  change ‖(H (x - q 0) * ∏ j : Fin n, K (q j.castSucc - q j.succ)) * H (z - q (Fin.last n))‖ ≤ _
  rw [← uvOrderedChainKernel_eq_product, norm_mul]
  exact mul_le_mul_of_nonneg_left (hHBound _) (norm_nonneg _)

/-- Exact stochastic-to-spatial identification for a single physical chain
    of arbitrary length. Each Gaussian position comes from the actual word;
    pair weights are the periodized microscopic covariance. -/
theorem uvPhysicalSmoothedWord_expectation_connected_one {L B : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (x z : PAMTorus L) (f : C(PAMTorus L, ℂ))
    (hf : ∀ y, f y = (compactTorusHeat4 L δ (z - y) : ℂ)) (n : ℕ) (w : Fin (n + 1) → Bool) :
    let H (a : PAMTorus L) := (compactTorusHeat4 L δ a : ℂ)
    let K := angledHeatPath4 L u m 1
    let hKI := angledHeatPath4_integrable L hu huRe m 1
    let F (ω : Ω) := uvConvolution volume H (uvPhysicalHeatPathHeat_integrable hδ)
      (uvPathProfile volume K hKI (A ω) 1 f n w) x
    Integrable F P ∧ (∫ ω, F ω ∂P) =
        ∫ q : Fin (n + 1) → PAMTorus L, uvPhysicalChainHeatAmplitude4 L u m δ x z n q *
          ∑ p ∈ diagramWickMatchingLists (uvGaussianPositions w),
            (p.map (fun e => physicalUVCovariance4 L φ (q e.1 - q e.2))).prod := by
  let X := PAMTorus L
  letI := uvPhysicalPathHaar_negInvariant L
  let H (a : X) := (compactTorusHeat4 L δ a : ℂ)
  let K := angledHeatPath4 L u m 1
  let hKI := angledHeatPath4_integrable L hu huRe m 1
  let hHI : Integrable H := uvPhysicalHeatPathHeat_integrable hδ
  let S := uvGaussianPositions w
  let amp := uvPhysicalChainHeatAmplitude4 L u m δ x z n
  have hH : Measurable H := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L δ)
  have hK : Measurable K := angledHeatPath4_measurable L hu huRe m 1
  have hAeq : (fun ω => uvConvolution volume H hHI (uvPathProfile volume K hKI (A ω) 1 f n w) x) =ᵐ[P]
      fun ω => ∫ q : Fin (n + 1) → X, amp q * ((∏ i ∈ S, ξ (q i) ω : ℝ) : ℂ) := by
    filter_upwards [hA] with ω hω
    rw [uvSmoothedWord_eq_orderedIntegral volume H K hH hK hHI hKI (A ω) f n w x, ← volume_pi]
    apply integral_congr_ae
    exact .of_forall fun q => by
      have hProd : (∏ i ∈ S, (A ω) (q i)) = ((∏ i ∈ S, ξ (q i) ω : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        exact prod_congr rfl fun i _ => hω (q i)
      rw [uvOrderedWordAmplitude_eq_gaussianPositions, hf]
      change ((H (x - q 0) * ∏ j : Fin n, K (q j.castSucc - q j.succ)) *
        (∏ i ∈ S, (A ω) (q i))) * H (z - q (Fin.last n)) = _
      rw [hProd]
      simp only [amp, uvPhysicalChainHeatAmplitude4, H, K]
      ring
  obtain ⟨hInt, hWick⟩ := diagramMollified_path_Wick_fubini (volume : Measure (Fin (n + 1) → X)) W
    hφM hB ξ hξ hVersion (fun i q => q i) (fun i => measurable_pi_apply i) S amp
    (uvPhysicalChainHeatAmplitude4_measurable L hu huRe m δ x z n)
    (uvPhysicalChainHeatAmplitude4_integrable L hu huRe m hδ x z n)
  refine ⟨hInt.integral_prod_right.congr hAeq.symm, ?_⟩
  change (∫ ω, uvConvolution volume H hHI (uvPathProfile volume K hKI (A ω) 1 f n w) x ∂P) = _
  rw [integral_congr_ae hAeq, hWick]
  apply integral_congr_ae
  exact .of_forall fun q => by
    let c (i j : Fin (n + 1)) := ∫ y, torusRealMollifier L φ (q i - y) * torusRealMollifier L φ (q j - y)
    have hCov (i j : Fin (n + 1)) : (c i j : ℂ) = physicalUVCovariance4 L φ (q i - q j) :=
      (physicalUVCovariance4_eq_integral hL hφ hc (q i) (q j)).symm
    have hPair (p : List (Fin (n + 1) × Fin (n + 1))) : ((diagramWickListWeight c p : ℝ) : ℂ) =
        (p.map (fun e => physicalUVCovariance4 L φ (q e.1 - q e.2))).prod := by
      induction p with
      | nil => simp [diagramWickListWeight]
      | cons e p ih =>
        simp only [diagramWickListWeight, List.map_cons, List.prod_cons, Complex.ofReal_mul, hCov] at ih ⊢
        rw [ih]
    change amp q * ↑(uvRealWickSum c S) = amp q * _
    rw [diagramWickMatchingLists_sum c S, Complex.ofReal_sum]
    congr 1
    exact sum_congr rfl fun p _ => hPair p

/-- All retained degrees of the actual finite one-slot mean, evaluated on
    the two exterior heat profiles. The degree bound `b+2d ≤ r` and the
    Wick pair weights refer to the actual ordered insertion word. -/
theorem uvPhysicalSmoothedVertex_coeff_mean {L B : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (x z : PAMTorus L) (f : C(PAMTorus L, ℂ)) (hf : ∀ y, f y = (compactTorusHeat4 L δ (z - y) : ℂ))
    {G Q : ℂ[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q) (r M : ℕ) :
    let H (a : PAMTorus L) := (compactTorusHeat4 L δ a : ℂ)
    let K := angledHeatPath4 L u m 1
    let hKI := angledHeatPath4_integrable L hu huRe m 1
    let hHI := uvPhysicalHeatPathHeat_integrable (L := L) hδ
    (∫ ω, uvConvolution volume H hHI ((finiteVertex (M + 1)
      (C (uvMultiplication (A ω)) * G.map (algebraMap ℂ (Module.End ℂ C(PAMTorus L, ℂ))) +
        (-Q).map (algebraMap ℂ (Module.End ℂ C(PAMTorus L, ℂ))))
      (C (uvConvolution volume K hKI))).coeff r f) x ∂P) =
      ∑ j ∈ range (M + 1), ∑ w : Fin (j + 1) → Bool,
        if (uvGaussianPositions w).card + 2 * uvBareVertexCount j w ≤ r then
          (G ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount j w).coeff r *
            ∫ q : Fin (j + 1) → PAMTorus L, uvPhysicalChainHeatAmplitude4 L u m δ x z j q *
              ∑ p ∈ diagramWickMatchingLists (uvGaussianPositions w),
                (p.map (fun e => physicalUVCovariance4 L φ (q e.1 - q e.2))).prod
        else 0 := by
  let H (a : PAMTorus L) := (compactTorusHeat4 L δ a : ℂ)
  let K := angledHeatPath4 L u m 1
  let hKI := angledHeatPath4_integrable L hu huRe m 1
  let hHI : Integrable H := uvPhysicalHeatPathHeat_integrable hδ
  let T (j : ℕ) (w : Fin (j + 1) → Bool) (ω : Ω) :=
    if (uvGaussianPositions w).card + 2 * uvBareVertexCount j w ≤ r then
      (G ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount j w).coeff r *
        uvConvolution volume H hHI (uvPathProfile volume K hKI (A ω) 1 f j w) x
    else 0
  have hWord (j : ℕ) (w : Fin (j + 1) → Bool) := uvPhysicalSmoothedWord_expectation_connected_one
    hL W hφ hc hφM hB ξ hξ hVersion A hA hu huRe m hδ x z f hf j w
  have hTerm (j : ℕ) (w : Fin (j + 1) → Bool) : Integrable (T j w) P := by
    unfold T
    by_cases hw : (uvGaussianPositions w).card + 2 * uvBareVertexCount j w ≤ r
    · simp only [hw, if_true]
      exact (hWord j w).1.const_mul _
    · simp only [hw, if_false]
      exact integrable_zero _ _ _
  calc
    _ = ∫ ω, ∑ j ∈ range (M + 1), ∑ w, T j w ω ∂P := by
      apply integral_congr_ae
      exact .of_forall fun ω =>
        uvSmoothedVertex_polynomial_coeff volume K H hKI hHI (A ω) f hG hQ r M x
    _ = ∑ j ∈ range (M + 1), ∑ w, ∫ ω, T j w ω ∂P := by
      rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun w _ => hTerm j w)]
      apply sum_congr rfl
      intro j _
      exact integral_finset_sum _ fun w _ => hTerm j w
    _ = _ := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro w _
      split
      · rename_i hw
        simp only [T, hw, if_true, integral_const_mul]
        exact congrArg (fun c : ℂ => _ * c) (hWord j w).2
      · rename_i hw
        simp only [T, hw, if_false, integral_zero]

end PAM4D
