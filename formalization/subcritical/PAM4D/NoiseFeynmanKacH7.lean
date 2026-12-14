import PAM4D.NoiseH7Transfer
import PAM4D.NoiseFixedGrowth
import PAM4D.BridgeFeynmanKac

/-! Identification of the weighted whole-space model with the real
Brownian-bridge Feynman–Kac kernel. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

/-- Input bridge laws on a common sample type. Only joint measurability
in the path sample and time, continuity of each path, and the proved
finite-dimensional bridge densities are used. -/
structure EuclideanBridgeLaws (Ξ : Type*) [MeasurableSpace Ξ] where
  law : ℝ → Space4 → Space4 → ProbabilityMeasure Ξ
  path : ℝ → Space4 → Space4 → Ξ → ℝ → Space4
  pathMeasurable : ∀ t x y, Measurable (Function.uncurry (path t x y))
  pathContinuous : ∀ t x y ζ, Continuous (path t x y ζ)
  marginals : ∀ {t : ℝ}, 0 < t → ∀ x y, HasOrderedBridgeMarginals
    (law t x y : Measure Ξ) (path t x y) volume euclideanHeatTransition t x y

/-- Literal real Feynman–Kac expectation with generator Δ. The
nonpositive time extension is zero. -/
def euclideanLiteralFeynmanKac {Ξ : Type*} [MeasurableSpace Ξ] (B : EuclideanBridgeLaws Ξ)
    (U : Space4 → ℝ) (z : BridgeTransferSpaceTime) : ℂ :=
  if 0 < z.1 then ((euclideanHeat4 z.1 (z.2.1 - z.2.2) *
    ∫ ζ, Real.exp (∫ s in (0 : ℝ)..z.1, U (B.path z.1 z.2.1 z.2.2 ζ s))
      ∂(B.law z.1 z.2.1 z.2.2 : Measure Ξ)) : ℝ) else 0

theorem bridgeWholeCutoff_eq_literalFeynmanKac {Ξ : Type*} [MeasurableSpace Ξ]
    (B : EuclideanBridgeLaws Ξ) {U : Space4 → ℝ} (hUc : Continuous U) {a b α p : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : ∀ z, |U z| ≤ a + b * ‖z‖) (χ : ℝ → ℝ) :
    bridgeWholeCutoff α p χ (fun z => (U z : ℂ)) =
      bridgePhysicalCutoff α p χ (euclideanLiteralFeynmanKac B U) := by
  have hNorm (z : Space4) : ‖(U z : ℂ)‖ ≤ a + b * ‖z‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hU z
  rw [bridgeWholeCutoff_eq ha hb hNorm]
  apply congrArg (bridgePhysicalCutoff α p χ)
  ext z : 1
  change bridgeDysonKernelPositive volume euclideanHeatTransition (fun x => (U x : ℂ)) z =
    euclideanLiteralFeynmanKac B U z
  by_cases ht : 0 < z.1
  · rw [bridgeDysonKernelPositive, euclideanLiteralFeynmanKac, if_pos ht, if_pos ht]
    letI : IsProbabilityMeasure (B.law z.1 z.2.1 z.2.2 : Measure Ξ) := inferInstance
    rw [euclidean_bridgeDysonKernel_linear_eq_feynmanKac _ (B.path z.1 z.2.1 z.2.2)
      (B.pathMeasurable _ _ _) (B.pathContinuous _ _ _) U hUc ha hb ht hU _ _ (B.marginals ht _ _)]
    simp only [bridgePathPotentialIntegral, intervalIntegral.integral_ofReal, ← Complex.ofReal_exp,
      integral_complex_ofReal, Complex.real_smul, Complex.ofReal_mul]
  · simp only [bridgeDysonKernelPositive, euclideanLiteralFeynmanKac, if_neg ht]

/-- At each positive physical cutoff the measurable weighted Fourier
element agrees almost surely with the literal Feynman–Kac field.
Its weighted physical kernel belongs to L¹ on the same event. -/
theorem bridgeWholeH7Model_ae_eq_literalFeynmanKac
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P}
    (bridges : EuclideanBridgeLaws Ξ)
    {ε R B K α p τ T : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (N : BridgePhysicalNoiseFamily W hR hφ hSupport hB)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχI : Integrable χ) (hχSupport : ∀ t, t ∉ Icc τ T → χ t = 0)
    (coupling : ℝ) (shift : ℝ → ℝ) :
    ∀ᵐ ω ∂P,
      let U (x : Space4) := bridgeNoiseCutoffCoupling coupling ε * N.whole ε x ω + shift ε
      let F := bridgePhysicalCutoff α p χ (euclideanLiteralFeynmanKac bridges U)
      Integrable F ∧ bridgeWholeH7Model α p χ coupling shift N.whole ε ω = bridgeH7Element F := by
  have hL : 1 ≤ bridgeGrowingPeriod ε := one_le_pow₀ ((one_le_inv₀ hε).2 hε₁)
  obtain ⟨hE, _⟩ := N.version ε hε hL
  filter_upwards [physicalEuclideanWhiteNoise_ae_linear_growth W hε hε₁ hR hB₀ hK₀
    hφ.continuous.measurable hSupport hB hK (N.whole ε) hE (N.wholeContinuous ε)] with ω hω
  obtain ⟨A, hA, hgrowth⟩ := hω
  let g := bridgeNoiseCutoffCoupling coupling ε
  let U (x : Space4) := g * N.whole ε x ω + shift ε
  have hUc : Continuous U := ((continuous_const : Continuous (fun _ : Space4 => g)).mul
    (N.wholeContinuous ε ω)).add continuous_const
  let a := |g| * A + |shift ε|
  let b := |g| * A
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hU (z : Space4) : |U z| ≤ a + b * ‖z‖ := by
    have h := abs_add_le (g * N.whole ε z ω) (shift ε)
    rw [abs_mul] at h
    refine h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (hgrowth z) (abs_nonneg _)) _).trans_eq ?_)
    dsimp [a, b]
    ring
  have hNorm (z : Space4) : ‖(U z : ℂ)‖ ≤ a + b * ‖z‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hU z
  have hI := bridgeWholeCutoff_integrable hα hp hτ hT ha hb hχ hχI hχSupport
    (Complex.continuous_ofReal.measurable.comp hUc.measurable) hNorm
  have he := bridgeWholeCutoff_eq_literalFeynmanKac bridges hUc ha hb hU (α := α) (p := p) χ
  change Integrable (bridgePhysicalCutoff α p χ (euclideanLiteralFeynmanKac bridges U)) ∧
    bridgeH7Element (bridgeWholeCutoff α p χ (fun z => (U z : ℂ))) =
      bridgeH7Element (bridgePhysicalCutoff α p χ (euclideanLiteralFeynmanKac bridges U))
  rw [← he]
  exact ⟨hI, rfl⟩

end PAM4D
