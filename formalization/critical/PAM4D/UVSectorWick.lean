import PAM4D.UVSectorArityGraph

/-!
# Connected Wick expansion for independently rotated white-noise vertices
-/

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators ENNReal Polynomial ContinuousMap Classical

noncomputable section
namespace PAM4D

private theorem uvSectorArityHaarNegInvariant (L : ℝ) [Fact (0 < L)] : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

section PhysicalArity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type} [Fintype V] {L B : ℝ} [Fact (0 < L)]

noncomputable local instance uvSectorPhysicalArityPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance uvSectorPhysicalArityBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- Actual arbitrary-arity cumulant of fixed operator words, with the
    independent insertion space `Fin (ℓ v + 1) → torus` in each slot.
    The covariance is the periodized microscopic kernel, and only Wick lists
    connecting all chain slots enter. -/
theorem uvSectorAritySmoothedWord_cumulant_connected (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ)
    (x z : V → PAMTorus L) (f : V → C(PAMTorus L, ℂ))
    (hf : ∀ v a, f v a = (compactTorusHeat4 L δ (z v - a) : ℂ)) (ℓ : V → ℕ)
    [LinearOrder (UVChainInsertion ℓ)] (w : ∀ v, Fin (ℓ v + 1) → Bool) (root : V) :
    let F (v : V) (ω : Ω) := uvAritySmoothedWord4 hδ (hu v) (huRe v) (m v) (A ω) (f v) (ℓ v) (w v) (x v)
    (∀ (p : Setoid V) (b : Quotient p), Integrable (fun ω => ∏ v : UVDependentBlock p b, F v.1 ω) P) ∧
    uvOrderedCumulant P F =
      ∫ a : ∀ v, Fin (ℓ v + 1) → PAMTorus L,
        (∏ v, uvPhysicalChainHeatAmplitude4 L (u v) (m v) δ (x v) (z v) (ℓ v) (a v)) *
        ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
            (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
          (p.map (fun e => physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod := by
  let X := PAMTorus L
  let Z (v : V) := Fin (ℓ v + 1) → X
  let F (v : V) (ω : Ω) := uvAritySmoothedWord4 hδ (hu v) (huRe v) (m v) (A ω) (f v) (ℓ v) (w v) (x v)
  let slot (i : UVChainInsertion ℓ) := i.1
  let pts (i : UVChainInsertion ℓ) (a : Z (slot i)) := a i.2
  let s := uvOrderedFamilyGaussianPositions ℓ w
  let amp (v : V) := uvPhysicalChainHeatAmplitude4 L (u v) (m v) δ (x v) (z v) (ℓ v)
  let chain := uvDependentMollifiedChain ξ slot pts s amp
  letI := uvSectorArityHaarNegInvariant L
  let H (y : X) := (compactTorusHeat4 L δ y : ℂ)
  have hH : Measurable H := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L δ)
  have hHI : Integrable H := uvArityHeat_integrable hδ
  have hWord : ∀ᵐ ω ∂P, ∀ v, F v ω = chain v ω := by
    filter_upwards [hA] with ω hω v
    let K := angledHeatPath4 L (u v) (m v) 1
    have hK : Measurable K := angledHeatPath4_measurable L (hu v) (huRe v) (m v) 1
    have hKI : Integrable K := angledHeatPath4_integrable L (hu v) (huRe v) (m v) 1
    change uvConvolution volume H hHI (uvPathProfile volume K hKI (A ω) 1 (f v) (ℓ v) (w v)) (x v) = _
    rw [uvSmoothedWord_eq_orderedIntegral volume H K hH hK hHI hKI (A ω) (f v) (ℓ v) (w v) (x v), ← volume_pi]
    unfold chain uvDependentMollifiedChain
    apply integral_congr_ae
    exact .of_forall fun q => by
      have hProd : (∏ j ∈ uvGaussianPositions (w v), A ω (q j)) =
          ((∏ i ∈ s.filter (fun i => slot i = v), ξ (uvDependentChainPoint slot pts v i q) ω : ℝ) : ℂ) := by
        change _ = ((∏ i ∈ (uvOrderedFamilyGaussianPositions ℓ w).filter (fun i => i.1 = v),
          ξ (uvDependentChainPoint slot pts v i q) ω : ℝ) : ℂ)
        rw [← uvOrderedFamilyGaussianPositions_fiber, Finset.prod_map, Complex.ofReal_prod]
        apply prod_congr rfl
        intro j _
        have hSame := uvDependentChainPoint_same slot pts (⟨v,j⟩ : UVChainInsertion ℓ) q
        change A ω (q j) = (ξ (uvDependentChainPoint slot pts v ⟨v,j⟩ q) ω : ℂ)
        rw [hSame]
        exact hω (q j)
      rw [uvOrderedWordAmplitude_eq_gaussianPositions, hf, hProd]
      change ((H (x v - q 0) * ∏ j : Fin (ℓ v), K (q j.castSucc - q j.succ)) * _) * H (z v - q (Fin.last (ℓ v))) = _
      simp only [amp, uvPhysicalChainHeatAmplitude4, H, K]
      ring
  have hCon := uvDependentMollifiedChain_cumulant_connected (Z := Z) W hφM hB ξ hξ hVersion root slot pts
    (fun i => measurable_pi_apply i.2) s amp
    (fun v => uvPhysicalChainHeatAmplitude4_measurable L (hu v) (huRe v) (m v) δ (x v) (z v) (ℓ v))
    (fun v => uvPhysicalChainHeatAmplitude4_integrable L (hu v) (huRe v) (m v) hδ (x v) (z v) (ℓ v))
  have hBlock (p : Setoid V) (b : Quotient p) :
      (fun ω => ∏ v : UVDependentBlock p b, F v.1 ω) =ᵐ[P]
        fun ω => ∏ v : UVDependentBlock p b, chain v.1 ω :=
    hWord.mono fun ω hω => prod_congr rfl fun v _ => hω v.1
  refine ⟨fun p b => (hCon.1 p b).congr (hBlock p b).symm, ?_⟩
  change uvOrderedCumulant P F = _
  unfold uvOrderedCumulant
  simp_rw [integral_congr_ae (hBlock _ _)]
  refine hCon.2.trans ?_
  apply integral_congr_ae
  exact .of_forall fun q => by
    let c (i j : UVChainInsertion ℓ) : ℝ := ∫ a,
      torusRealMollifier L φ (q i.1 i.2 - a) * torusRealMollifier L φ (q j.1 j.2 - a)
    have hCov (i j : UVChainInsertion ℓ) : (c i j : ℂ) = physicalUVCovariance4 L φ (q i.1 i.2 - q j.1 j.2) :=
      (physicalUVCovariance4_eq_integral hL hφ hc (q i.1 i.2) (q j.1 j.2)).symm
    have hPair (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) : ((diagramWickListWeight c p : ℝ) : ℂ) =
        (p.map (fun e => physicalUVCovariance4 L φ (q e.1.1 e.1.2 - q e.2.1 e.2.2))).prod := by
      induction p with
      | nil => simp [diagramWickListWeight]
      | cons e p ih =>
        simp only [diagramWickListWeight, List.map_cons, List.prod_cons, Complex.ofReal_mul, hCov] at ih ⊢
        rw [ih]
    let t := (diagramWickMatchingLists s).filter
      (fun pairs => ∀ v, UVReach (diagramWickProjectedEdges slot pairs) root v)
    change (∏ v, amp v (q v)) * ↑(∑ p ∈ t, diagramWickListWeight c p) =
      (∏ v, amp v (q v)) * ∑ p ∈ t, (p.map (fun e => physicalUVCovariance4 L φ (q e.1.1 e.1.2 - q e.2.1 e.2.2))).prod
    rw [Complex.ofReal_sum]
    congr 1
    exact sum_congr rfl fun p _ => hPair p

end PhysicalArity

/-- The connected Wick integral with its true dependent insertion spaces and
    physical boundary heat, propagator, and covariance factors. -/
def uvSectorArityConnectedPhysicalWord4 {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
    (u m : V → ℂ) (δ : ℝ) (x z : V → PAMTorus L) (φ : Coordinates 4 → ℝ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder ℓ) : ℂ :=
  letI := ord
  ∫ a : ∀ v, Fin (ℓ v + 1) → PAMTorus L,
    (∏ v, uvPhysicalChainHeatAmplitude4 L (u v) (m v) δ (x v) (z v) (ℓ v) (a v)) *
    ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
      (p.map (fun e => physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type} [Fintype V] {L B : ℝ} [Fact (0 < L)]

noncomputable local instance uvSectorPhysicalCoeffPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance uvSectorPhysicalCoeffBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- Cumulants of arbitrary retained coefficients of the actual smoothed UV
    vertices. The expansion keeps each slot's separate degree, operator
    parameters, boundary points, and true Gaussian insertion positions. -/
theorem uvSectorAritySmoothedCoefficient_cumulant_connected (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ)
    (x z : V → PAMTorus L) (f : V → C(PAMTorus L, ℂ))
    (hf : ∀ v a, f v a = (compactTorusHeat4 L δ (z v - a) : ℂ))
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V)
    (ord : ∀ ℓ : V → ℕ, LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder) :
    uvOrderedCumulant P (fun v ω => uvAritySmoothedCoefficient4 hδ (hu v) (huRe v) (m v)
      (G v) (Q v) (M v) (r v) (A ω) (f v) (x v)) =
      ∑ a : ∀ v, UVWordIndex (M v),
        (∏ v, uvArityWordCoefficient (G v) (Q v) (r v) (a v)) *
          uvSectorArityConnectedPhysicalWord4 u m δ x z φ root (fun v => (a v).1) (fun v => (a v).2)
            (ord (fun v => (a v).1)) := by
  let J (v : V) := UVWordIndex (M v)
  letI (v : V) : Inhabited (J v) := ⟨⟨0, fun _ => false⟩⟩
  let c (v : V) (a : J v) := uvArityWordCoefficient (G v) (Q v) (r v) a
  let Y (v : V) (a : J v) (ω : Ω) :=
    uvAritySmoothedWord4 hδ (hu v) (huRe v) (m v) (A ω) (f v) a.1 a.2 (x v)
  let X (v : V) (a : J v) (ω : Ω) := c v a * Y v a ω
  have hExpand (v : V) (ω : Ω) : uvAritySmoothedCoefficient4 hδ (hu v) (huRe v) (m v)
      (G v) (Q v) (M v) (r v) (A ω) (f v) (x v) = ∑ a : J v, X v a ω :=
    uvAritySmoothedCoefficient4_words hδ (hu v) (huRe v) (m v) (hG v) (hQ v) (M v) (r v) (A ω) (f v) (x v)
  simp_rw [hExpand]
  have hWick (a : ∀ v, J v) :
      (∀ (p : Setoid V) (b : Quotient p), Integrable (fun ω => ∏ v : UVDependentBlock p b, Y v.1 (a v.1) ω) P) ∧
      uvOrderedCumulant P (fun v ω => Y v (a v) ω) =
        uvSectorArityConnectedPhysicalWord4 u m δ x z φ root (fun v => (a v).1) (fun v => (a v).2)
          (ord (fun v => (a v).1)) := by
    letI := ord (fun v => ((a v).1 : ℕ))
    exact uvSectorAritySmoothedWord_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA
      u m hu huRe hδ x z f hf (fun v => (a v).1) (fun v => (a v).2) root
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


/-- Each individual Wick diagram is integrable at all exterior positions.
    This permits exchanging the connected sum and the insertion integral. -/
theorem uvAritySectorDiagramAmplitude4_integrable (hL : 1 ≤ L) (u m : V → ℂ)
    (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (x z : V → PAMTorus L)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    Integrable (uvAritySectorDiagramAmplitude4 u m δ x z φ ℓ p) := by
  let Z := ∀ v, Fin (ℓ v + 1) → PAMTorus L
  let A (a : Z) := ∏ v, uvPhysicalChainHeatAmplitude4 L (u v) (m v) δ (x v) (z v) (ℓ v) (a v)
  let C (a : Z) (e : UVChainInsertion ℓ × UVChainInsertion ℓ) :=
    physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2)
  have hA : Integrable A := Integrable.fintype_prod_dep (fun v =>
    uvPhysicalChainHeatAmplitude4_integrable L (hu v) (huRe v) (m v) hδ (x v) (z v) (ℓ v))
  have hCov : Measurable (physicalUVCovariance4 L φ) := periodizedMollifierCorrelation_measurable hL
    (Complex.continuous_ofReal.comp hφ) (hc.comp_left Complex.ofReal_zero)
  obtain ⟨B, _, hB, _, hUniform⟩ := periodizedMollifierCorrelation_unit_bounds
    (Complex.continuous_ofReal.comp hφ) (hc.comp_left Complex.ofReal_zero) 0
  have hC (e : UVChainInsertion ℓ × UVChainInsertion ℓ) : Measurable (fun a => C a e) :=
    hCov.comp (((measurable_pi_apply e.1.2).comp (measurable_pi_apply e.1.1)).sub
      ((measurable_pi_apply e.2.2).comp (measurable_pi_apply e.2.1)))
  have hCprod (l : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
      Measurable (fun a : Z => (l.map (C a)).prod) ∧
        ∀ a : Z, ‖(l.map (C a)).prod‖ ≤ B ^ l.length := by
    induction l with
    | nil => simp
    | cons e l ih =>
      refine ⟨(hC e).mul ih.1, fun a => ?_⟩
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
      exact mul_le_mul ((hUniform hL).1 _) (ih.2 a) (norm_nonneg _) hB
  have hBound : Integrable (fun a : Z => ‖A a‖ * B ^ p.length) :=
    hA.norm.mul_const _
  exact hBound.mono' (hA.aestronglyMeasurable.mul (hCprod p).1.aestronglyMeasurable)
    (.of_forall fun a => by
      change ‖A a * (p.map (C a)).prod‖ ≤ ‖A a‖ * B ^ p.length
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hCprod p).2 a) (norm_nonneg _))

/-- Pull the finite connected pairing sum outside the insertion integral. -/
theorem uvSectorArityConnectedPhysicalWord4_eq_sum_integrals (hL : 1 ≤ L) (u m : V → ℂ)
    (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (x z : V → PAMTorus L)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) :
    letI := ord
    uvSectorArityConnectedPhysicalWord4 u m δ x z φ root ℓ w ord =
      ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
          (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
        ∫ a, uvAritySectorDiagramAmplitude4 u m δ x z φ ℓ p a := by
  letI := ord
  rw [← integral_finset_sum _ (fun p _ => uvAritySectorDiagramAmplitude4_integrable hL u m hu huRe hδ x z hφ hc ℓ p)]
  unfold uvSectorArityConnectedPhysicalWord4
  simp only [uvAritySectorDiagramAmplitude4, mul_sum]


end PAM4D
