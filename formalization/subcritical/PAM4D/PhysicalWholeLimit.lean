import PAM4D.BareShiftBound
import PAM4D.NoiseFeynmanKacH7

/-! Whole-space transfer for the physical cutoff, bare mass-one shift,
and literal Brownian-bridge Feynman–Kac kernel. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

/-- The weighted mass-one centering with the limiting time change. -/
def wholeWeightedMassCenterH7 (α p β : ℝ) (χ : ℝ → ℝ) : BridgeH7 :=
  bridgeH7Element (bridgePhysicalCutoff α p χ (fun z =>
    ((β * wholeMassiveHeat (β * z.1) (z.2.1 - z.2.2)) : ℝ)))

/-- The terminal whole-space transfer with the same finite mass-one
counterterm on both spaces. At every physical cutoff the whole-space
random element represents the real Feynman–Kac kernel almost surely. -/
theorem physicalWholeFeynmanKac_weightedH7_limit_of_growing_torus_of_shift
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) (P : Measure Ω))
    (bridges : EuclideanBridgeLaws Ξ)
    {R B K Λ D α p β τ T : ℝ} (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχI : Integrable χ) (hχSupport : ∀ t, t ∉ Icc τ T → χ t = 0)
    {coupling : ℝ} (hcoup : |coupling| ≤ Λ)
    (shift : ℝ → ℝ) (hShift : ∀ᶠ ε : ℝ in 𝓝[>] 0, |shift ε| ≤ D * bridgeGrowingPeriod ε)
    (H : Ω → BridgeH7) (hH : Measurable H) :
    let ξ := bridgePhysicalNoiseFamily W hR hφ hSupport hB
    let g := bridgeNoiseCutoffCoupling coupling
    let M (_ : ℝ) := wholeWeightedMassCenterH7 α p β χ
    let Swhole := bridgeWholeH7Model α p χ coupling shift ξ.whole
    let Storus := bridgeTorusH7Model α p χ coupling shift ξ.torus
    let hSwhole := bridgeWholeH7Model_measurable α (by linarith : 0 ≤ p) hχ coupling shift ξ.wholeMeasurable
    let hStorus := bridgeTorusH7Model_measurable α (by linarith : 0 ≤ p) hχ coupling shift ξ.torusMeasurable
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᵐ ω ∂(P : Measure Ω),
      let U (x : Space4) := g ε * ξ.whole ε x ω + shift ε
      let F := bridgePhysicalCutoff α p χ (euclideanLiteralFeynmanKac bridges U)
      Integrable F ∧ Swhole ε ω = bridgeH7Element F) ∧
    (ConvergesInLaw P (𝓝[>] 0) (X := normalizedDifference g Storus M)
      (fun ε => measurable_normalizedDifference (hStorus ε)) hH →
      ConvergesInLaw P (𝓝[>] 0) (X := normalizedDifference g Swhole M)
        (fun ε => measurable_normalizedDifference (hSwhole ε)) hH) := by
  let ξ := bridgePhysicalNoiseFamily W hR hφ hSupport hB
  dsimp only []
  constructor
  · intro ε hε hε₁
    exact bridgeWholeH7Model_ae_eq_literalFeynmanKac bridges hε hε₁ hR hB₀ hK₀ hφ hSupport hB hK
      ξ hα hp hτ hT χ hχ hχI hχSupport coupling shift
  · exact whole_space_weightedH7_limit_of_growing_torus hR hB₀ hK₀ hΛ
      hD hφ hSupport hB hK hα hp hτ hT χ hχ hχI hχSupport
      hcoup shift hShift
      (fun _ => wholeWeightedMassCenterH7 α p β χ) H hH


theorem physicalWholeFeynmanKac_weightedH7_limit_of_growing_torus
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) (P : Measure Ω))
    (bridges : EuclideanBridgeLaws Ξ)
    {R B K Λ A α p β τ T : ℝ} (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχI : Integrable χ) (hχSupport : ∀ t, t ∉ Icc τ T → χ t = 0)
    {coupling b : ℝ} (hcoup : |coupling| ≤ Λ) (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 2)
    (N : ℝ → ℕ) (C : ℝ → ℕ → ℝ)
    (hCoeff : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ q ∈ Finset.Icc 1 (N ε), |C ε q| ≤
        A * ε⁻¹ ^ 2 * (bridgeNoiseCutoffCoupling coupling ε) ^ 2 * b ^ (2 * q - 2))
    (H : Ω → BridgeH7) (hH : Measurable H) :
    let ξ := bridgePhysicalNoiseFamily W hR hφ hSupport hB
    let g := bridgeNoiseCutoffCoupling coupling
    let shift (ε : ℝ) := -(1 + physicalBareCounterterm (N ε) (C ε))
    let M (_ : ℝ) := wholeWeightedMassCenterH7 α p β χ
    let Swhole := bridgeWholeH7Model α p χ coupling shift ξ.whole
    let Storus := bridgeTorusH7Model α p χ coupling shift ξ.torus
    let hSwhole := bridgeWholeH7Model_measurable α (by linarith : 0 ≤ p) hχ coupling shift ξ.wholeMeasurable
    let hStorus := bridgeTorusH7Model_measurable α (by linarith : 0 ≤ p) hχ coupling shift ξ.torusMeasurable
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᵐ ω ∂(P : Measure Ω),
      let U (x : Space4) := g ε * ξ.whole ε x ω + shift ε
      let F := bridgePhysicalCutoff α p χ (euclideanLiteralFeynmanKac bridges U)
      Integrable F ∧ Swhole ε ω = bridgeH7Element F) ∧
    (ConvergesInLaw P (𝓝[>] 0) (X := normalizedDifference g Storus M)
      (fun ε => measurable_normalizedDifference (hStorus ε)) hH →
      ConvergesInLaw P (𝓝[>] 0) (X := normalizedDifference g Swhole M)
        (fun ε => measurable_normalizedDifference (hSwhole ε)) hH) := by
  let shift (ε : ℝ) := -(1 + physicalBareCounterterm (N ε) (C ε))
  exact physicalWholeFeynmanKac_weightedH7_limit_of_growing_torus_of_shift (β := β)
    W bridges hR hB₀ hK₀ hΛ (D := 1 + 2 * A * Λ ^ 2) (by positivity) hφ hSupport hB hK
    hα hp hτ hT χ hχ hχI hχSupport hcoup shift (physicalBareShift_growingPeriod_eventually N C hA hΛ hcoup hb hb₁ hCoeff) H hH

end PAM4D
