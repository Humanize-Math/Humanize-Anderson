import PAM4D.TorusBareParity
import PAM4D.TaggedTerminalConjugation

/-!
# Reality of microscopic bare coefficients at real mass
-/

open Filter Function MeasureTheory Polynomial
open scoped ComplexConjugate ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

omit [MeasurableSpace Ω] in
private theorem taggedTerminalFourierObservation4_zero_integral {u m : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hm : 0 < (m * u).re) (G Q : ℂ[X]) (N d : ℕ)
    (A : Ω → C(T, ℂ)) (ω : Ω) :
    taggedTerminalFourierObservation4 (L := L) hu huRe m hm G Q N d 0 A ω =
      ∫ x, ((finiteVertex (N + 1) (uvBoundedPotential (A ω) G Q)
        (C (angledConvolutionResolvent4 L hu huRe m hm))).coeff d (1 : C(T, ℂ))) x := by
  have hOne : taggedStochasticCharacter4 L 0 = (1 : C(T, ℂ)) :=
    ContinuousMap.ext fun x ↦ taggedStochasticCharacter4_zero L x
  unfold taggedTerminalFourierObservation4
  rw [taggedStochasticCharacter4_convolution_at_zero]
  simp only [neg_zero, hOne, ContinuousMap.one_apply, one_mul]

set_option maxHeartbeats 850000 in
/-- Conjugating the normalized bare polynomial at a positive real mass
preserves its actual terminal normalization. Uniqueness forces its
retained scalar coefficients to be real. -/
theorem stochasticNormalizedBarePolynomial_coeff_conj_realMass (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAm : StronglyMeasurable A) (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N d : ℕ) (g : ℝ) {a : ℝ} (ha : 0 < a) (hd : d ≤ N) :
    let hm : 0 < ((a : ℂ) * 1).re := by simpa only [mul_one, Complex.ofReal_re] using ha
    let K := angledConvolutionResolvent4 L (u := 1) norm_one (by norm_num) a hm
    let b := stochasticNormalizedBarePolynomial A hAm hMom (0 : T) N K g
    conj (b.coeff d) = b.coeff d := by
  intro hm K b
  let m := (a : ℂ)
  let G := monomial 1 (g : ℂ)
  let Q := b.map (starRingEnd ℂ)
  have hb₀ : b.coeff 0 = 0 := stochasticNormalizedBarePolynomial_coeff_zero A hAm hMom K N g
  have hQ₀ : Q.coeff 0 = 0 := by simp only [Q, coeff_map, hb₀, map_zero]
  have hG : G.map (starRingEnd ℂ) = G := by
    dsimp only [G]
    rw [Polynomial.map_monomial]
    exact congrArg (monomial 1) (Complex.conj_ofReal g)
  have hmStar : star m = m := Complex.conj_ofReal a
  have hStarA : ∀ᵐ ω ∂P, star (A ω) = A ω := taggedRealSample4_of_version A ξ hA
  have hQb : ∀ j ≤ N, Q.coeff j = b.coeff j := by
    refine stochasticTerminalBare_unique A hAm hMom K G Q b N (by simp [G]) hQ₀ hb₀ ?_
    intro j hj hj₀
    have hB := torusTerminalVertex_integrated_mean_zero W hφ hM ξ hξ hV A hA hAm hMom
      (angledResolventHeat4 L 1 m) (angledResolventHeat4_measurable norm_one (by norm_num))
      (angledResolventHeat4_integrable L (u := 1) norm_one (by norm_num) m hm) N j g hj hj₀
    let f (Q₀ : ℂ[X]) (ω : Ω) := taggedTerminalFourierObservation4 (L := L) (u := 1) norm_one
      (by norm_num) m hm G Q₀ N j 0 A ω
    have hTest : f Q =ᵐ[P] fun ω ↦ conj (f b ω) := by
      filter_upwards [hStarA] with ω hω
      have h := taggedTerminalFourierObservation4_conjugate_real_ray (L := L) m hm
        (by simpa only [hmStar] using hm) G b N j 0 A ω
      have hA' : (fun v ↦ star (A v)) ω = A ω := hω
      simp only [hmStar, hG, neg_zero] at h
      unfold f Q
      change taggedTerminalFourierObservation4 (L := L) (u := 1) norm_one
        (by norm_num) m hm G (b.map (starRingEnd ℂ)) N j 0 A ω = _
      unfold taggedTerminalFourierObservation4 at h ⊢
      rw [hA'] at h
      exact h
    have hB' : (∫ ω, f b ω ∂P) = 0 := by
      simp only [f, taggedTerminalFourierObservation4_zero_integral]
      exact hB
    have hQ' : (∫ ω, f Q ω ∂P) = 0 := by
      rw [integral_congr_ae hTest, integral_conj, hB', map_zero]
    have h := hQ'.trans hB'.symm
    simpa only [f, taggedTerminalFourierObservation4_zero_integral] using h
  have h := hQb d hd
  dsimp only [Q] at h
  rw [coeff_map] at h
  exact h

end PAM4D
