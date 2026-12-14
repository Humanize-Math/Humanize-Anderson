import PAM4D.PhysicalWilsonStochasticCumulant
import PAM4D.PhysicalStochasticTransformed
import PAM4D.AngledDaughterSmoothing

/-!
# Exact deconvolved hierarchy of the physical Wilson-clock cumulants
-/

open Finset MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
  (L : ℝ) [Fact (0 < L)] {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)

local instance deconvolvedSourceVolumeNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

set_option maxHeartbeats 600000 in
/-- The original periodized white-noise cumulants in the Wilson clock
have the deconvolved source with genuine heat smoothing of both daughters.
The same connector, after multiplication by the Jacobian, satisfies the
two normalized spatial contraction bounds. -/
theorem exists_periodizedWhiteNoiseWilsonCumulant_hasDerivAt_deconvolved
    (p : ℕ) {R B₀ : ℝ} (hL : 1 ≤ L) (hR₀ : 0 ≤ R) (noise : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hBound : ∀ x, |φ x| ≤ B₀)
    (m : V → ℂ) (hm : ∀ i, 1 ≤ (m i * u).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ)) (x : V → PAMTorus L)
    {ε ρ γ δ c t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hSector : c ≤ u.re)
    (hsmall : 2 * δ * (Real.exp (2 * γ)) ^ 2 ≤ c / 2)
    (ht : t < wilsonFullEnd ε ρ γ) (hcorner : t ≠ wilsonShortEnd ε ρ) :
    ∃ A : Ω → C(PAMTorus L, ℂ), StronglyMeasurable A ∧
      (∀ z, (fun ω ↦ A ω z) =ᵐ[P] fun ω ↦ (noise.evaluate (mollifierNoiseTest
        (torusRealMollifier_measurable hL hR₀ hφ.continuous.measurable hSupport)
        (torusRealMollifier_abs_le hL hR₀ hSupport hBound) z) ω : ℂ)) ∧
      let s := wilsonHeatTime ε ρ γ t
      let r := wilsonRadius ρ γ s
      let θ := u * (s : ℂ) - (2 * δ * r ^ 2 : ℝ)
      let hTime := δ * r ^ 2
      let H (i : V) (z : PAMTorus L) :=
        u * Complex.exp (-(m i * u) * (s : ℂ)) * compactTorusComplexHeat4 L θ z
      let X (i : V) (v : ℝ) (ω : Ω) :=
        uvAngledTestedVertexPath L hu huRe (m i) (G i) (Q i) (M i) (n i)
          (uvBoundedConvolution volume (J i) (hJI i)) (f i) (x i) v (A ω)
      let I (i : V) := {ij // ij ∈ antidiagonal (n i)}
      let W (i : V) (a : C(PAMTorus L, ℂ)) :=
        finiteVertex (M i + 1) (uvBoundedPotential a (G i) (Q i))
          (C (angledConvolutionPath4 L hu huRe (m i) s))
      ∃ (hHeat : 0 < hTime) (B : Ω → ℝ) (hB : ∀ ω, 1 ≤ B ω)
          (hPow : ∀ d : ℕ, Integrable (fun ω ↦ B ω ^ d) P) (Z : V → momentEnvelopeAlgebra B hB)
          (left right : ∀ i, I i → PAMTorus L × PAMTorus L → momentEnvelopeAlgebra B hB),
        (∀ i ω, (Z i).1 ω = X i s ω) ∧
        (∀ i j z ω, (left i j z).1 ω =
          uvBoundedComplexHeatConvolution L (hTime : ℂ) hHeat
            (uvReverseVertexCoefficient volume (angledHeatPath4_integrable L hu huRe (m i) s)
              (A ω) 1 (uvAnchoredSmoothingProfile L (J i) (x i)) (G i) (-Q i) (M i) j.1.1) z.1 *
            H i (z.1 - z.2) ∧
          (right i j z).1 ω = uvBoundedComplexHeatConvolution L (hTime : ℂ) hHeat
            ((W i (A ω)).coeff j.1.2 (f i)) z.2) ∧
        HasDerivAt (fun v ↦ uvOrderedCumulant P (fun i ↦ X i (wilsonHeatTime ε ρ γ v)))
          (wilsonClockJacobian ρ γ s • ∑ i, ∫ z : PAMTorus L × PAMTorus L, ∑ j : I i,
            cumulantConnectorSource (momentEnvelopeExpectation hPow) Z i (left i j z) (right i j z)
            ∂(volume.prod volume)) t ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
          (∀ z : PAMTorus L, ENNReal.ofReal (r ^ 2) *
            ‖wilsonClockJacobian ρ γ s • H i z‖ₑ ≤ ENNReal.ofReal C) ∧
          (∀ a : PAMTorus L, ENNReal.ofReal (r⁻¹ ^ 2) *
            (∫⁻ z, compactTorusHeatWeight L r p (a - z) *
              ‖wilsonClockJacobian ρ γ s • H i (a - z)‖ₑ) ≤ ENNReal.ofReal C) := by
  obtain ⟨A, hA, _, hSample, hMom⟩ :=
    exists_periodizedWhiteNoiseSampleMoments hL hR₀ noise hφ hcφ hSupport hBound
  refine ⟨A, hA, hSample, ?_⟩
  intro s r θ hTime H X I W
  have hs : 0 < s := wilsonHeatTime_pos hε hγ ht
  have hr : 0 < r := by
    change 0 < wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t)
    rw [wilsonRadius_heatTime hε hρ hγ ht]
    positivity
  have hHeat : 0 < hTime := by change 0 < δ * r ^ 2; positivity
  obtain ⟨C, hC, hNorm⟩ := compactTorusAngledWilsonConnector_bounds p hρ hρ₁ hγ hδ.le hc hc₁ hsmall
  have hu₀ : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
  have hDummy : 1 ≤ (u⁻¹ * u).re := by simp only [inv_mul_cancel₀ hu₀, Complex.one_re, le_rfl]
  have hθ : 0 < θ.re := (hNorm L u u⁻¹ hL hs hu hSector hDummy).1
  let T (_ : V) := uvBoundedComplexHeatConvolution L (hTime : ℂ) hHeat
  have hHM (i : V) : Measurable (H i) :=
    measurable_const.mul (compactTorusComplexHeat4_measurable L hθ)
  have hHI (i : V) : Integrable (H i) :=
    (compactTorusComplexHeat4_integrable L θ hθ).const_mul _
  have hPair (i : V) (l r₀ : C(PAMTorus L, ℂ)) :=
    uvAngledConnector_daughter_smoothing L hγ hs (m := m i) (u := u) hδ l r₀ hr hθ
  obtain ⟨B, hB, hPow, Z, left, right, hZ, hDaughters, hd⟩ :=
    uvAngledSmoothedVertexCumulant_hasDerivAt_transformedConnector L hu huRe m hG hQ M n hn J f hJI x
      A hA hMom hs T H hHM hHI hPair
  refine ⟨hHeat, B, hB, hPow, Z, left, right, hZ, hDaughters,
    hasDerivAt_wilsonClock hε hρ hγ ht hcorner hd, C, hC, ?_⟩
  intro i
  have hH (z : PAMTorus L) : wilsonClockJacobian ρ γ s • H i z =
      compactTorusAngledWilsonConnector L ρ γ δ s u (m i) z := by
    simp only [H, compactTorusAngledWilsonConnector, θ, r, wilsonAmplitude, Complex.real_smul]
    ring
  simpa only [hH] using (hNorm L u (m i) hL hs hu hSector (hm i)).2

end PAM4D
