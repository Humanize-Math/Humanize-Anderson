import PAM4D.WilsonTerminalFourier
import PAM4D.TaggedTerminalConjugation
import PAM4D.TaggedParametrixFourier
import PAM4D.PhysicalLinearResolventVariance
import PAM4D.TorusContinuousSector

/-! Identification of arbitrary mixed-sector terminal observations with
actual numerical coefficients, including conjugate Green data. -/

open Function MeasureTheory Polynomial Set Submodule
open scoped BigOperators ComplexConjugate ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T,ℂ) →L[ℂ] C(T,ℂ)
local notation "R" => PhysicalTorusOperator L

omit [Fact (0 < L)] in
private theorem torusFreeResolventSymbol_conjugate (m : ℂ) (k : Grid 4) :
    torusFreeResolventSymbol L (star m) k = star (torusFreeResolventSymbol L m (-k)) := by
  have h : periodicFrequency L (-k) = -periodicFrequency L k := by
    ext j
    simp [periodicFrequency,gridPoint]
  have hs : squareSum (periodicFrequency L (-k)) = squareSum (periodicFrequency L k) := by
    simp [h,squareSum]
  unfold torusFreeResolventSymbol
  rw [hs]
  change ((starRingEnd ℂ) m + (squareSum (periodicFrequency L k) : ℂ))⁻¹ =
    (starRingEnd ℂ) ((m + (squareSum (periodicFrequency L k) : ℂ))⁻¹)
  rw [map_inv₀,map_add,Complex.conj_ofReal]

theorem taggedConjugateOperator4_sectorResolvent {u m : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m*u).re)
    (hus : ‖star u‖ = 1) (husRe : 0 < (star u).re) (hmus : 0 < (star m * star u).re) :
    taggedConjugateOperator4 T (angledConvolutionResolvent4 L hu huRe m hmu) =
      angledConvolutionResolvent4 L hus husRe (star m) hmus := by
  have hd : Dense (span ℂ (range (torusFourierMonomial (L := L))) : Set C(T,ℂ)) := by
    rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,torusFourierMonomial_dense]
    rfl
  apply ContinuousLinearMap.ext_on hd
  rintro - ⟨k,rfl⟩
  change star (angledConvolutionResolvent4 L hu huRe m hmu (star (torusFourierMonomial k))) =
    angledConvolutionResolvent4 L hus husRe (star m) hmus (torusFourierMonomial k)
  rw [← torusFourierMonomial_neg k,angledConvolutionResolvent4_monomial,
    angledConvolutionResolvent4_monomial,star_smul,torusFourierMonomial_neg,star_star,
    torusFreeResolventSymbol_conjugate]

theorem torusContinuousSectorResolvent_conjugate {u m : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m*u).re) :
    taggedConjugateOperator4 T (torusContinuousSectorResolvent m) =
      torusContinuousSectorResolvent (star m) := by
  have hus : ‖star u‖ = 1 := by rwa [norm_star]
  have husRe : 0 < (star u).re := huRe
  have hmus : 0 < (star m * star u).re := by
    change 0 < ((starRingEnd ℂ) m * (starRingEnd ℂ) u).re
    rwa [← map_mul,Complex.conj_re]
  rw [torusContinuousSectorResolvent_eq_ray hu huRe hmu,torusContinuousSectorResolvent_eq_ray hus husRe hmus]
  exact taggedConjugateOperator4_sectorResolvent hu huRe hmu hus husRe hmus

theorem wilsonVertexOnGreen_conjugate (K : Op) (G Q : ℂ[X]) (M n : ℕ) (A : C(T,ℂ)) :
    taggedConjugateOperator4 T (wilsonVertexOnGreen K G Q M n A) =
      wilsonVertexOnGreen (taggedConjugateOperator4 T K) (G.map (starRingEnd ℂ))
        (Q.map (starRingEnd ℂ)) M n (star A) := by
  let e := taggedConjugateOperator4 T
  unfold wilsonVertexOnGreen
  have hmap : (finiteVertex (M+1) (uvBoundedPotential A G Q) (C K)).map e =
      finiteVertex (M+1) ((uvBoundedPotential A G Q).map e) ((C K).map e) := by
    simp only [finiteVertex,neumann,Polynomial.map_mul,Polynomial.map_sum,Polynomial.map_pow]
  change e ((finiteVertex (M+1) (uvBoundedPotential A G Q) (C K)).coeff n) = _
  rw [← coeff_map,hmap,Polynomial.map_C]
  simp only [e,taggedConjugateOperator4_uvBoundedPotential]

theorem wilsonOperatorFourierObservation_conjugate (K : Op) (k l : Grid 4) :
    wilsonOperatorFourierObservation (taggedConjugateOperator4 T K) (-k) (-l) =
      star (wilsonOperatorFourierObservation K k l) := by
  unfold wilsonOperatorFourierObservation
  change (∫ x, compactTorusCharacter L (-k) x *
      (star (K (star (taggedStochasticCharacter4 L (-l))))) x) =
    (starRingEnd ℂ) (∫ x, compactTorusCharacter L k x * K (taggedStochasticCharacter4 L l) x)
  rw [taggedStochasticCharacter4_neg_eq_star l,star_star,← integral_conj]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change taggedStochasticCharacter4 L (-k) x * (star (K (taggedStochasticCharacter4 L l))) x = _
    rw [taggedStochasticCharacter4_neg_eq_star k,ContinuousMap.star_apply,ContinuousMap.star_apply]
    change (starRingEnd ℂ) (compactTorusCharacter L k x) *
        (starRingEnd ℂ) (K (taggedStochasticCharacter4 L l) x) =
      (starRingEnd ℂ) (compactTorusCharacter L k x * K (taggedStochasticCharacter4 L l) x)
    rw [map_mul]

/-- In the physical orthonormal basis the unnormalized terminal vertex
Fourier observation is multiplied by both free denominators and L⁻⁴. -/
theorem torusSectorParametrix_terminalFourier (M j : ℕ) (hj : 0 < j) {u m : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m * u).re)
    {b : ℝ} (hb : 0 < b)
    (hDen : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖)
    (A : C(T,ℂ)) (g : ℂ) (Q : Finset ℕ) (B : ℕ → ℂ) (k l : Grid 4) :
    let K := torusContinuousSectorResolvent (L := L) m
    let G := torusSectorResolvent m hb hDen
    let U := torusPotentialPolynomial (torusMultiplication (g • A)) Q (fun q ↦ algebraMap ℂ R (B q))
    torusOperatorKernelCoeff ((torusParametrixPolynomial (M+1) G U).coeff j) k l =
      (torusFreeResolventSymbol L m k * torusFreeResolventSymbol L m l * ((L⁻¹ ^ 4 : ℝ) : ℂ)) *
        wilsonOperatorFourierObservation
          (wilsonVertexOnGreen K (monomial 1 g) (∑ q ∈ Q, monomial (2 * q) (B q)) M j A) k (-l) := by
  intro K G U
  let V := wilsonVertexOnGreen K (monomial 1 g) (∑ q ∈ Q, monomial (2 * q) (B q)) M j A
  let W := (finiteVertex (M+1) U (C G)).coeff j
  have hGreen : ∀ f, torusContinuousToL2 (K f) = G (torusContinuousToL2 f) := by
    intro f
    dsimp only [K,G]
    rw [torusContinuousSectorResolvent_eq_ray hu huRe hmu]
    exact torusContinuousToL2_sectorResolvent hu huRe hmu hb hDen f
  have hW (f : C(T,ℂ)) : torusContinuousToL2 (V f) = W (torusContinuousToL2 f) :=
    torusContinuousToL2_vertex_coefficient_withGreen K G hGreen (M+1) j A g Q B f
  have hCoeff : (torusParametrixPolynomial (M+1) G U).coeff j = G * W * G := by
    rw [torusParametrixPolynomial_eq]
    simp only [W,coeff_add,coeff_C_mul,coeff_mul_C,coeff_C,if_neg hj.ne',zero_add]
  rw [hCoeff,torusSectorResolvent_sandwich_mode,torusOperatorKernelCoeff_of_intertwines hW,← mul_assoc]
  congr 1
  unfold wilsonOperatorFourierObservation
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change conj (torusFourierMonomial k x) * V (torusFourierMonomial l) x =
      compactTorusCharacter L k x * V (taggedStochasticCharacter4 L (-l)) x
    rw [torusFourierMonomial_eq_tagged l,← show (torusFourierMonomial (L := L) (-k)) x =
      conj (torusFourierMonomial k x) from congrArg (fun f : C(T,ℂ) ↦ f x) (torusFourierMonomial_neg k),
      torusFourierMonomial_eq_tagged,neg_neg]
    rfl

end PAM4D
