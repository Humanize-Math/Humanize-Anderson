import PAM4D.WilsonCutoffWick
import PAM4D.WilsonSplitEndpointDensity

/-!
# Physical stochastic coefficients at arbitrary Green cutoff
-/

open Finset MeasureTheory Polynomial
open scoped BigOperators Polynomial ContinuousMap Classical

noncomputable section
namespace PAM4D

/-- The retained degree-`r` coefficient of the actual smoothed operator vertex. -/
def wilsonAritySmoothedCoefficient4 {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (cut : ℝ)
    (G Q : ℂ[X]) (M r : ℕ) (A f : C(PAMTorus L, ℂ)) (x : PAMTorus L) : ℂ :=
  let action := algebraMap ℂ (Module.End ℂ C(PAMTorus L, ℂ))
  let green := uvConvolution volume (angledHeatPath4 L u m cut) (angledHeatPath4_integrable L hu huRe m cut)
  let heat := uvConvolution volume (fun y => (compactTorusHeat4 L δ y : ℂ)) (uvArityHeat_integrable hδ)
  heat ((finiteVertex (M + 1) (C (uvMultiplication A) * G.map action + (-Q).map action) (C green)).coeff r f) x

set_option maxHeartbeats 600000 in
theorem wilsonSmoothedVertexEndpoint_eq_arity {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (cut : ℝ)
    (G Q : ℂ[X]) (M n : ℕ) (A : C(PAMTorus L, ℂ)) (x y : PAMTorus L) :
    wilsonSmoothedVertexEndpoint hu huRe m G Q M n hδ cut A x y =
      wilsonAritySmoothedCoefficient4 hδ hu huRe m cut G Q M n A (uvArityRightHeatProfile4 hδ y) x := by
  let T := PAMTorus L
  let f := uvArityRightHeatProfile4 hδ y
  let W := finiteVertex (M + 1) (uvBoundedPotential A G Q) (C (angledConvolutionPath4 L hu huRe m cut))
  let V := finiteVertex (M + 1)
    (C (uvMultiplication A) * G.map (algebraMap ℂ (Module.End ℂ C(T, ℂ))) +
      (-Q).map (algebraMap ℂ (Module.End ℂ C(T, ℂ))))
    (C (uvConvolution volume (angledHeatPath4 L u m cut) (angledHeatPath4_integrable L hu huRe m cut)))
  let ρ : (C(T, ℂ) →L[ℂ] C(T, ℂ)) →+* Module.End ℂ C(T, ℂ) :=
    ContinuousLinearMap.toLinearMapRingHom
  have hPayload : W.map ρ = V := by
    have hPot : (uvBoundedPotential A G Q).map ρ =
        C (uvMultiplication A) * G.map (algebraMap ℂ (Module.End ℂ C(T, ℂ))) +
          (-Q).map (algebraMap ℂ (Module.End ℂ C(T, ℂ))) := uvBoundedPotential_map_toLinearMap A G Q
    have hK : (C (angledConvolutionPath4 L hu huRe m cut)).map ρ =
        C (uvConvolution volume (angledHeatPath4 L u m cut) (angledHeatPath4_integrable L hu huRe m cut)) := by
      rw [Polynomial.map_C]
      rfl
    unfold W V
    simp only [finiteVertex_eq_sum, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      hPot, hK]
  have hV : V.coeff n = (W.coeff n).toLinearMap := by
    rw [← hPayload, Polynomial.coeff_map]
    rfl
  unfold wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
  rw [uvBoundedComplexHeatConvolution_real_time hδ]
  change uvConvolution volume (fun z : T ↦ (compactTorusHeat4 L δ z : ℂ)) (uvArityHeat_integrable hδ)
      ((W.coeff n).toLinearMap f) x =
    uvConvolution volume (fun z : T ↦ (compactTorusHeat4 L δ z : ℂ)) (uvArityHeat_integrable hδ)
      (V.coeff n f) x
  rw [hV]

theorem wilsonAritySmoothedCoefficient4_words {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (cut : ℝ)
    {G Q : ℂ[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q)
    (M r : ℕ) (A f : C(PAMTorus L, ℂ)) (x : PAMTorus L) :
    wilsonAritySmoothedCoefficient4 hδ hu huRe m cut G Q M r A f x =
      ∑ a : UVWordIndex M, uvArityWordCoefficient G Q r a *
        wilsonAritySmoothedWord4 hδ hu huRe m cut A f a.1 a.2 x := by
  let H (y : PAMTorus L) := (compactTorusHeat4 L δ y : ℂ)
  let K := angledHeatPath4 L u m cut
  have hKI : Integrable K := angledHeatPath4_integrable L hu huRe m cut
  have hHI : Integrable H := uvArityHeat_integrable hδ
  unfold wilsonAritySmoothedCoefficient4
  dsimp only
  rw [uvSmoothedVertex_polynomial_coeff _ _ _ _ _ _ _ hG hQ r M x, Fintype.sum_sigma]
  let term (j : ℕ) (w : Fin (j + 1) → Bool) :=
    if (uvGaussianPositions w).card + 2 * uvBareVertexCount j w ≤ r then
      (G ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount j w).coeff r *
        ∫ y, H y * (uvPathProfile volume K hKI A 1 f j w) (x - y)
    else 0
  change (∑ j ∈ range (M + 1), ∑ w, term j w) = _
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ w, term j w) (M + 1)]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro w hw
  simp only [term, uvArityWordCoefficient, wilsonAritySmoothedWord4, ite_mul, zero_mul]
  rfl

/-- The connected Wick integral with its true dependent insertion spaces and
    physical boundary heat, propagator, and covariance factors. -/
def wilsonArityConnectedPhysicalWord4 {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
    (u : ℂ) (m : V → ℂ) (δ cut : ℝ) (x z : V → PAMTorus L) (φ : Coordinates 4 → ℝ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder ℓ) : ℂ :=
  letI := ord
  ∫ a : ∀ v, Fin (ℓ v + 1) → PAMTorus L,
    (∏ v, wilsonChainHeatAmplitude4 L u (m v) δ cut (x v) (z v) (ℓ v) (a v)) *
    ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
      (p.map (fun e => physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type} [Fintype V] {L B : ℝ} [Fact (0 < L)]

noncomputable local instance wilsonPhysicalCoeffPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance wilsonPhysicalCoeffBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- Cumulants of arbitrary retained coefficients of the actual smoothed UV
    vertices. The expansion keeps each slot's separate degree, operator
    parameters, boundary points, and true Gaussian insertion positions. -/
theorem wilsonAritySmoothedCoefficient_cumulant_connected (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    (x z : V → PAMTorus L) (f : V → C(PAMTorus L, ℂ))
    (hf : ∀ v a, f v a = (compactTorusHeat4 L δ (z v - a) : ℂ))
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V)
    (ord : ∀ ℓ : V → ℕ, LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder) :
    uvOrderedCumulant P (fun v ω => wilsonAritySmoothedCoefficient4 hδ hu huRe (m v) cut
      (G v) (Q v) (M v) (r v) (A ω) (f v) (x v)) =
      ∑ a : ∀ v, UVWordIndex (M v),
        (∏ v, uvArityWordCoefficient (G v) (Q v) (r v) (a v)) *
          wilsonArityConnectedPhysicalWord4 u m δ cut x z φ root (fun v => (a v).1) (fun v => (a v).2)
            (ord (fun v => (a v).1)) := by
  let J (v : V) := UVWordIndex (M v)
  letI (v : V) : Inhabited (J v) := ⟨⟨0, fun _ => false⟩⟩
  let c (v : V) (a : J v) := uvArityWordCoefficient (G v) (Q v) (r v) a
  let Y (v : V) (a : J v) (ω : Ω) :=
    wilsonAritySmoothedWord4 hδ hu huRe (m v) cut (A ω) (f v) a.1 a.2 (x v)
  let X (v : V) (a : J v) (ω : Ω) := c v a * Y v a ω
  have hExpand (v : V) (ω : Ω) : wilsonAritySmoothedCoefficient4 hδ hu huRe (m v) cut
      (G v) (Q v) (M v) (r v) (A ω) (f v) (x v) = ∑ a : J v, X v a ω :=
    wilsonAritySmoothedCoefficient4_words hδ hu huRe (m v) cut (hG v) (hQ v) (M v) (r v) (A ω) (f v) (x v)
  simp_rw [hExpand]
  have hWick (a : ∀ v, J v) :
      (∀ (p : Setoid V) (b : Quotient p), Integrable (fun ω => ∏ v : UVDependentBlock p b, Y v.1 (a v.1) ω) P) ∧
      uvOrderedCumulant P (fun v ω => Y v (a v) ω) =
        wilsonArityConnectedPhysicalWord4 u m δ cut x z φ root (fun v => (a v).1) (fun v => (a v).2)
          (ord (fun v => (a v).1)) := by
    letI := ord (fun v => ((a v).1 : ℕ))
    exact wilsonAritySmoothedWord_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA
      hu huRe m hδ cut x z f hf (fun v => (a v).1) (fun v => (a v).2) root
  have hI (a : ∀ v, J v) (p : Setoid V) (b : Quotient p) :
      Integrable (fun ω => ∏ v : UVDependentBlock p b, X v.1 (a v.1) ω) P := by
    apply (((hWick a).1 p b).const_mul (∏ v : UVDependentBlock p b, c v.1 (a v.1))).congr
    exact .of_forall fun ω => (prod_mul_distrib (f := fun v : UVDependentBlock p b => c v.1 (a v.1))
      (g := fun v => Y v.1 (a v.1) ω)).symm
  rw [uvOrderedCumulant_sum_choices X hI]
  apply sum_congr rfl
  intro a ha
  change uvOrderedCumulant P (fun v ω => c v (a v) * Y v (a v) ω) = _
  rw [uvOrderedCumulant_mul_slots (fun v => c v (a v)) (fun v ω => Y v (a v) ω), (hWick a).2]

end PAM4D
