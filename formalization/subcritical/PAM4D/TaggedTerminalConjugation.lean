import PAM4D.TaggedTerminalVariance

/-!
# Actual conjugate Fourier system on the real heat ray
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

private def taggedConjugateCLM4 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A : C(X,ℂ) →L[ℂ] C(X,ℂ)) : C(X,ℂ) →L[ℂ] C(X,ℂ) where
  toFun f := star (A (star f))
  map_add' f g := by simp only [star_add,map_add]
  map_smul' c f := by simp only [RingHom.id_apply,star_smul,map_smul,star_star]
  cont := continuous_star.comp (A.continuous.comp continuous_star)

/-- Conjugate both the input and the output of the sampled complex
operator. This preserves composition order and polynomial degree. -/
def taggedConjugateOperator4 (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    (C(X,ℂ) →L[ℂ] C(X,ℂ)) →+* (C(X,ℂ) →L[ℂ] C(X,ℂ)) where
  toFun := taggedConjugateCLM4
  map_zero' := by ext f x; simp [taggedConjugateCLM4]
  map_one' := by ext f x; simp [taggedConjugateCLM4]
  map_add' A B := by ext f x; simp [taggedConjugateCLM4]
  map_mul' A B := by
    ext f x
    change (star (A (B (star f)))) x = (star (A (star (star (B (star f)))))) x
    rw [star_star]

private theorem taggedConjugateOperator4_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A : C(X,ℂ) →L[ℂ] C(X,ℂ)) (f : C(X,ℂ)) : taggedConjugateOperator4 X A f = star (A (star f)) := rfl

private theorem taggedConjugateOperator4_algebraMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (c : ℂ) : taggedConjugateOperator4 X (algebraMap ℂ (C(X,ℂ) →L[ℂ] C(X,ℂ)) c) = algebraMap ℂ _ (star c) := by
  ext f x
  simp only [taggedConjugateOperator4_apply,Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,star_smul,star_star]

private theorem taggedConjugateOperator4_uvBoundedMultiplication {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (A : C(X,ℂ)) :
    taggedConjugateOperator4 X (uvBoundedMultiplication A) = uvBoundedMultiplication (star A) := by
  ext f x
  change star (A x * star (f x)) = star (A x) * f x
  rw [star_mul,star_star,mul_comm]

theorem taggedConjugateOperator4_uvBoundedPotential {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (A : C(X,ℂ)) (G Q : ℂ[X]) :
    (uvBoundedPotential A G Q).map (taggedConjugateOperator4 X) =
      uvBoundedPotential (star A) (G.map (starRingEnd ℂ)) (Q.map (starRingEnd ℂ)) := by
  let R := C(X,ℂ) →L[ℂ] C(X,ℂ)
  have h : (taggedConjugateOperator4 X).comp (algebraMap ℂ R) = (algebraMap ℂ R).comp (starRingEnd ℂ) :=
    RingHom.ext fun c => taggedConjugateOperator4_algebraMap c
  dsimp only [R] at h
  simp only [uvBoundedPotential,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_neg,Polynomial.map_map,h,taggedConjugateOperator4_uvBoundedMultiplication]

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem taggedConjugateOperator4_uvBoundedConvolution (K Kstar : T → ℂ)
    (hK : Integrable K) (hKs : Integrable Kstar) (hStar : ∀ x, Kstar x = star (K x)) :
    taggedConjugateOperator4 T (uvBoundedConvolution volume K hK) = uvBoundedConvolution volume Kstar hKs := by
  ext f x
  change starRingEnd ℂ (∫ y : T, K y * star (f (x-y))) = ∫ y : T, Kstar y * f (x-y)
  rw [← integral_conj]
  apply integral_congr_ae
  exact .of_forall fun y => by
    change star (K y * star (f (x-y))) = Kstar y * f (x-y)
    rw [star_mul,star_star,hStar,mul_comm]

theorem angledResolventHeat4_real_ray_star (m : ℂ) (d : T) :
    angledResolventHeat4 L 1 (star m) d = star (angledResolventHeat4 L 1 m d) := by
  change angledResolventHeat4 L 1 (star m) d = starRingEnd ℂ (angledResolventHeat4 L 1 m d)
  unfold angledResolventHeat4
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have hPos : 0 < t := ht
  simp only [angledHeatPathIntegrand4, mul_one, one_mul, angledTorusHeat4_one L hPos]
  change Complex.exp (-(starRingEnd ℂ m)*(t : ℂ)) * (compactTorusHeat4 L t d : ℂ) =
    starRingEnd ℂ (Complex.exp (-m*(t : ℂ)) * (compactTorusHeat4 L t d : ℂ))
  simp only [map_mul,← Complex.exp_conj,map_neg,Complex.conj_ofReal]

theorem taggedConjugateOperator4_resolvent_real_ray (m : ℂ) (hm : 0 < (m*1).re)
    (hms : 0 < (star m*1).re) :
    taggedConjugateOperator4 T (angledConvolutionResolvent4 L (u := 1) (by simp) (by simp) m hm) =
      angledConvolutionResolvent4 L (u := 1) (by simp) (by simp) (star m) hms :=
  taggedConjugateOperator4_uvBoundedConvolution _ _ _ _ (angledResolventHeat4_real_ray_star m)

theorem taggedStochasticCharacter4_neg_eq_star (k : Grid 4) :
    taggedStochasticCharacter4 L (-k) = star (taggedStochasticCharacter4 L k) := by
  ext x
  change compactTorusCharacter L (-k) x = starRingEnd ℂ (compactTorusCharacter L k x)
  let z := torusRepresentative4 L x
  let D (j : Grid 4) := ∑ i : Fin 4, periodicFrequency L j i * z i
  have hD : D (-k) = - D k := by
    simp only [D,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_mul,Finset.sum_neg_distrib]
  change spatialCharacter (periodicFrequency L (-k)) z = starRingEnd ℂ (spatialCharacter (periodicFrequency L k) z)
  simp only [spatialCharacter, ← Complex.ofReal_sum]
  change Complex.exp (-Complex.I * (D (-k) : ℂ)) = starRingEnd ℂ (Complex.exp (-Complex.I * (D k : ℂ)))
  rw [hD, ← Complex.exp_conj]
  congr 1
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 850000 in
omit [MeasurableSpace Ω] in
/-- Conjugating the mass and insertion polynomials, reversing the mode,
and conjugating the common sample gives the exact conjugate terminal
Fourier observation at every degree. -/
theorem taggedTerminalFourierObservation4_conjugate_real_ray (m : ℂ)
    (hm : 0 < (m*1).re) (hms : 0 < (star m*1).re) (G Q : ℂ[X]) (M n : ℕ) (k : Grid 4)
    (A : Ω → C(T,ℂ)) (ω : Ω) :
    taggedTerminalFourierObservation4 (L := L) (u := 1) (by simp) (by simp) (star m) hms
      (G.map (starRingEnd ℂ)) (Q.map (starRingEnd ℂ)) M n (-k) (fun v => star (A v)) ω =
      star (taggedTerminalFourierObservation4 (L := L) (u := 1) (by simp) (by simp) m hm G Q M n k A ω) := by
  let e := taggedConjugateOperator4 T
  let K := angledConvolutionResolvent4 L (u := 1) (by simp) (by simp) m hm
  let Ks := angledConvolutionResolvent4 L (u := 1) (by simp) (by simp) (star m) hms
  let W := (finiteVertex (M+1) (uvBoundedPotential (A ω) G Q) (C K)).coeff n
  let Ws := (finiteVertex (M+1) (uvBoundedPotential (star (A ω)) (G.map (starRingEnd ℂ))
    (Q.map (starRingEnd ℂ))) (C Ks)).coeff n
  have hK : taggedConjugateOperator4 T K = Ks := taggedConjugateOperator4_resolvent_real_ray m hm hms
  have hW : e W = Ws := by
    unfold W Ws
    have hMap : (finiteVertex (M+1) (uvBoundedPotential (A ω) G Q) (C K)).map e =
        finiteVertex (M+1) ((uvBoundedPotential (A ω) G Q).map e) ((C K).map e) := by
      let R := C(T,ℂ) →L[ℂ] C(T,ℂ)
      exact map_finiteVertex (R := R[X]) (S := R[X]) (Polynomial.mapRingHom e) (M+1)
        (uvBoundedPotential (A ω) G Q) (C K)
    rw [← Polynomial.coeff_map,hMap]
    simp only [Polynomial.map_C,e,taggedConjugateOperator4_uvBoundedPotential,hK]
  let χ := taggedStochasticCharacter4 L (-k)
  let χs := taggedStochasticCharacter4 L (-(-k))
  have hχ : χs = star χ := taggedStochasticCharacter4_neg_eq_star (-k)
  let H := uvBoundedConvolution volume χ (taggedStochasticCharacter4_integrable L (-k))
  let Hs := uvBoundedConvolution volume χs (taggedStochasticCharacter4_integrable L (-(-k)))
  have hH : e H = Hs := taggedConjugateOperator4_uvBoundedConvolution _ _ _ _
    (fun x => congrArg (fun z : C(T,ℂ) => z x) hχ)
  change Hs (Ws χs) 0 = star (H (W χ) 0)
  rw [← hH, ← hW, hχ]
  change (taggedConjugateOperator4 T H (taggedConjugateOperator4 T W (star χ))) 0 = _
  simp only [taggedConjugateOperator4_apply,star_star,ContinuousMap.star_apply]

/-- The physical conjugate system uses the conjugate mass, conjugate
coefficients, and negated Fourier mode, all on the same real heat ray. -/
def TaggedTerminalFourierSystem4.conjugateReal (X : TaggedTerminalFourierSystem4 1) :
    TaggedTerminalFourierSystem4 1 where
  mass := star X.mass
  massSector := by simpa only [mul_one, Complex.star_def, Complex.conj_re] using X.massSector
  linear := X.linear.map (starRingEnd ℂ)
  bare := X.bare.map (starRingEnd ℂ)
  mode := -X.mode

omit [MeasurableSpace Ω] in
theorem TaggedTerminalFourierSystem4.observation_conjugateReal (X : TaggedTerminalFourierSystem4 1)
    (M n : ℕ) (A : Ω → C(T,ℂ)) (ω : Ω) (hA : star (A ω) = A ω) :
    X.conjugateReal.observation (by simp) (by simp) M n A ω =
      star (X.observation (by simp) (by simp) M n A ω) := by
  have h := taggedTerminalFourierObservation4_conjugate_real_ray X.mass X.massSector
    X.conjugateReal.massSector X.linear X.bare M n X.mode A ω
  unfold TaggedTerminalFourierSystem4.observation
  simpa only [TaggedTerminalFourierSystem4.conjugateReal, taggedTerminalFourierObservation4, hA] using h

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- Physical same-noise variance on the real heat ray. The second-slot
models are the actual conjugate operators with the opposite mode. A
real-valued common noise version therefore discharges both conjugacy
conditions in the four-model estimate. -/
theorem taggedTerminalFourierSystemVariance_real_rate (X Y : TaggedTerminalFourierSystem4 1)
    {M d : ℕ} (h : 2*d ≤ M) (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ n : ℕ, Integrable (fun ω => (1+‖A ω‖)^n) P)
    (hReal : ∀ᵐ ω ∂P, star (A ω) = A ω)
    (ref : TaggedL1Algebra M) {E₀ E₁ E₂ E₃ : ℝ}
    (ha : ‖taggedTerminalFourierSystemPair4 (P := P) (u := 1) (by simp) (by simp) X X.conjugateReal M A-ref‖ ≤ E₀)
    (hb : ‖taggedTerminalFourierSystemPair4 (P := P) (u := 1) (by simp) (by simp) X Y.conjugateReal M A-ref‖ ≤ E₁)
    (hc : ‖taggedTerminalFourierSystemPair4 (P := P) (u := 1) (by simp) (by simp) Y X.conjugateReal M A-ref‖ ≤ E₂)
    (he : ‖taggedTerminalFourierSystemPair4 (P := P) (u := 1) (by simp) (by simp) Y Y.conjugateReal M A-ref‖ ≤ E₃) :
    let F := taggedCenterObservation4 P (X.observation (by simp) (by simp) M d A)
    let G := taggedCenterObservation4 P (Y.observation (by simp) (by simp) M d A)
    (L^4)⁻¹ * (∫ ω, ‖F ω-G ω‖^2 ∂P) ≤ E₀+E₁+E₂+E₃ := by
  have hConj (U : TaggedTerminalFourierSystem4 1) :
      U.conjugateReal.observation (by simp) (by simp) M d A =ᵐ[P]
        fun ω => star (U.observation (by simp) (by simp) M d A ω) := by
    filter_upwards [hReal] with ω hω
    exact U.observation_conjugateReal M d A ω hω
  exact taggedTerminalFourierSystemVariance_rate (by simp) (by simp) X Y X.conjugateReal Y.conjugateReal
    h A hA hMom (hConj X) (hConj Y) ref ha hb hc he

omit [IsProbabilityMeasure P] in
/-- The actual jointly real continuous version used by the white-noise
endpoint hierarchy is conjugation invariant almost surely. -/
theorem taggedRealSample4_of_version (A : Ω → C(T,ℂ)) (ξ : T → Ω → ℝ)
    (hA : ∀ᵐ ω ∂P, ∀ z, A ω z = (ξ z ω : ℂ)) : ∀ᵐ ω ∂P, star (A ω) = A ω := by
  filter_upwards [hA] with ω hω
  ext z
  rw [ContinuousMap.star_apply,hω,Complex.star_def,Complex.conj_ofReal]

end PAM4D
