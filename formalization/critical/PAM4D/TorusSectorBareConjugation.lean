import PAM4D.TorusSectorBare
import PAM4D.SectorTerminalNumericalMode
import PAM4D.TorusTerminalNormalization

/-!
# Conjugation of the actual normalized microscopic bare polynomial on the slit
-/

open Filter Function MeasureTheory Polynomial
open scoped ComplexConjugate ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 850000 in
theorem torusSectorBarePolynomial_conjugate (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAm : StronglyMeasurable A) (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (g : ℝ) {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m*u).re) :
    (torusSectorBarePolynomial A hAm hMom N g m).map (starRingEnd ℂ) =
      torusSectorBarePolynomial A hAm hMom N g (star m) := by
  let G := monomial 1 (g : ℂ)
  let K := torusContinuousSectorResolvent (L := L) m
  let Kstar := torusContinuousSectorResolvent (L := L) (star m)
  let b := torusSectorBarePolynomial A hAm hMom N g m
  let bstar := torusSectorBarePolynomial A hAm hMom N g (star m)
  let Q := b.map (starRingEnd ℂ)
  have huStar : ‖star u‖ = 1 := by rwa [norm_star]
  have huReStar : 0 < (star u).re := huRe
  have hmStar : 0 < (star m * star u).re := by
    change 0 < ((starRingEnd ℂ) m * (starRingEnd ℂ) u).re
    rwa [← map_mul,Complex.conj_re]
  have hK : taggedConjugateOperator4 T K = Kstar :=
    torusContinuousSectorResolvent_conjugate hu huRe hmu
  have hb₀ : b.coeff 0 = 0 := stochasticNormalizedBarePolynomial_coeff_zero A hAm hMom K N g
  have hbStar₀ : bstar.coeff 0 = 0 := stochasticNormalizedBarePolynomial_coeff_zero A hAm hMom Kstar N g
  have hQ₀ : Q.coeff 0 = 0 := by simp only [Q,coeff_map,hb₀,map_zero]
  have hG : G.map (starRingEnd ℂ) = G := by
    dsimp only [G]
    rw [Polynomial.map_monomial]
    exact congrArg (monomial 1) (Complex.conj_ofReal g)
  have hStarA : ∀ᵐ ω ∂P, star (A ω) = A ω := taggedRealSample4_of_version A ξ hA
  have hTest (j : ℕ) : (fun ω ↦ wilsonOperatorFourierObservation (wilsonVertexOnGreen Kstar G Q N j (A ω)) 0 0) =ᵐ[P]
      fun ω ↦ conj (wilsonOperatorFourierObservation (wilsonVertexOnGreen K G b N j (A ω)) 0 0) := by
    filter_upwards [hStarA] with ω hω
    have h := wilsonOperatorFourierObservation_conjugate (wilsonVertexOnGreen K G b N j (A ω)) 0 0
    simpa only [neg_zero,wilsonVertexOnGreen_conjugate,hK,hG,Q,hω] using h
  have hOne : taggedStochasticCharacter4 L 0 = (1 : C(T, ℂ)) :=
    ContinuousMap.ext fun x ↦ taggedStochasticCharacter4_zero L x
  have hChar (x : T) : compactTorusCharacter L 0 x = 1 := taggedStochasticCharacter4_zero L x
  have hZ (j : ℕ) (hj : j ≤ N) (hj₀ : 0 < j) :
      (∫ ω, wilsonOperatorFourierObservation (wilsonVertexOnGreen K G b N j (A ω)) 0 0 ∂P) = 0 := by
    have h := torusTerminalVertex_integrated_mean_zero W hφ hM ξ hξ hV A hA hAm hMom
      (angledResolventHeat4 L u m) (angledResolventHeat4_measurable hu huRe)
      (angledResolventHeat4_integrable L hu huRe m hmu) N j g hj hj₀
    simpa only [G,b,K,torusSectorBarePolynomial_eq_ray A hAm hMom N g hu huRe hmu,
      torusContinuousSectorResolvent_eq_ray hu huRe hmu,wilsonOperatorFourierObservation,
      wilsonVertexOnGreen,hChar,hOne,one_mul] using h
  have hZstar (j : ℕ) (hj : j ≤ N) (hj₀ : 0 < j) :
      (∫ ω, wilsonOperatorFourierObservation (wilsonVertexOnGreen Kstar G bstar N j (A ω)) 0 0 ∂P) = 0 := by
    have h := torusTerminalVertex_integrated_mean_zero W hφ hM ξ hξ hV A hA hAm hMom
      (angledResolventHeat4 L (star u) (star m)) (angledResolventHeat4_measurable huStar huReStar)
      (angledResolventHeat4_integrable L huStar huReStar (star m) hmStar) N j g hj hj₀
    simpa only [G,bstar,Kstar,torusSectorBarePolynomial_eq_ray A hAm hMom N g huStar huReStar hmStar,
      torusContinuousSectorResolvent_eq_ray huStar huReStar hmStar,wilsonOperatorFourierObservation,
      wilsonVertexOnGreen,hChar,hOne,one_mul] using h
  have hQb : ∀ j ≤ N, Q.coeff j = bstar.coeff j := by
    refine stochasticTerminalBare_unique A hAm hMom Kstar G Q bstar N (by simp [G]) hQ₀ hbStar₀ ?_
    intro j hj hj₀
    have hQ' : (∫ ω, wilsonOperatorFourierObservation (wilsonVertexOnGreen Kstar G Q N j (A ω)) 0 0 ∂P) = 0 := by
      rw [integral_congr_ae (hTest j),integral_conj,hZ j hj hj₀,map_zero]
    simpa only [wilsonOperatorFourierObservation,wilsonVertexOnGreen,hChar,hOne,one_mul]
      using hQ'.trans (hZstar j hj hj₀).symm
  change Q = bstar
  ext j
  by_cases hj : j ≤ N
  · exact hQb j hj
  · have hj' := lt_of_not_ge hj
    have hB := stochasticNormalizedBarePolynomial_coeff_above A hAm hMom K N j g hj'
    have hS := stochasticNormalizedBarePolynomial_coeff_above A hAm hMom Kstar N j g hj'
    change b.coeff j = 0 at hB
    change bstar.coeff j = 0 at hS
    simp only [Q,coeff_map,hB,hS,map_zero]

end PAM4D
