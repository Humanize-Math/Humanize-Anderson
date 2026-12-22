import PAM4D.WilsonCutoffEndpointStationarity
import PAM4D.WilsonSectorEndpointRegularity

/-!
# Stationarity of the actual finite-cutoff cumulant with independent heat rays
-/

open Filter Function MeasureTheory Finset Polynomial
open scoped BigOperators ENNReal Polynomial ContinuousMap Classical

noncomputable section
namespace PAM4D

private theorem wilsonSectorChainHaar_negInvariant (L : ℝ) [Fact (0 < L)] :
    (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

private theorem wilsonSectorGaussianPositions_fiber {V : Type} [Fintype V] (ℓ : V → ℕ)
    (w : ∀ v, Fin (ℓ v + 1) → Bool) (v : V) :
    (uvGaussianPositions (w v)).map (Function.Embedding.sigmaMk v) =
      (uvOrderedFamilyGaussianPositions ℓ w).filter (fun i => i.1 = v) := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    simpa [uvOrderedFamilyGaussianPositions, uvGaussianPositions] using hj
  · intro hi
    obtain ⟨k, j⟩ := i
    have hv : k = v := (mem_filter.mp hi).2
    subst k
    refine mem_map.mpr ⟨j, ?_, rfl⟩
    simpa [uvOrderedFamilyGaussianPositions, uvGaussianPositions] using (mem_filter.mp hi).1

section PhysicalArity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type} [Fintype V] {L B : ℝ} [Fact (0 < L)]

noncomputable local instance sectorCutoffArityPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance sectorCutoffArityBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- Actual arbitrary-arity cumulant of fixed operator words, with the
    independent insertion space `Fin (ℓ v + 1) → torus` in each slot.
    The covariance is the periodized microscopic kernel, and only Wick lists
    connecting all chain slots enter. -/
theorem wilsonSectorCutoffSmoothedWord_cumulant_connected (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    (x z : V → PAMTorus L) (f : V → C(PAMTorus L, ℂ))
    (hf : ∀ v a, f v a = (compactTorusHeat4 L δ (z v - a) : ℂ)) (ℓ : V → ℕ)
    [LinearOrder (UVChainInsertion ℓ)] (w : ∀ v, Fin (ℓ v + 1) → Bool) (root : V) :
    let F (v : V) (ω : Ω) := wilsonAritySmoothedWord4 hδ (hu v) (huRe v) (m v) cut (A ω) (f v) (ℓ v) (w v) (x v)
    (∀ (p : Setoid V) (b : Quotient p), Integrable (fun ω => ∏ v : UVDependentBlock p b, F v.1 ω) P) ∧
    uvOrderedCumulant P F =
      ∫ a : ∀ v, Fin (ℓ v + 1) → PAMTorus L,
        (∏ v, wilsonChainHeatAmplitude4 L (u v) (m v) δ cut (x v) (z v) (ℓ v) (a v)) *
        ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
            (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
          (p.map (fun e => physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod := by
  let X := PAMTorus L
  let Z (v : V) := Fin (ℓ v + 1) → X
  let F (v : V) (ω : Ω) := wilsonAritySmoothedWord4 hδ (hu v) (huRe v) (m v) cut (A ω) (f v) (ℓ v) (w v) (x v)
  let slot (i : UVChainInsertion ℓ) := i.1
  let pts (i : UVChainInsertion ℓ) (a : Z (slot i)) := a i.2
  let s := uvOrderedFamilyGaussianPositions ℓ w
  let amp (v : V) := wilsonChainHeatAmplitude4 L (u v) (m v) δ cut (x v) (z v) (ℓ v)
  let chain := uvDependentMollifiedChain ξ slot pts s amp
  letI := wilsonSectorChainHaar_negInvariant L
  let H (y : X) := (compactTorusHeat4 L δ y : ℂ)
  have hH : Measurable H := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L δ)
  have hHI : Integrable H := uvArityHeat_integrable hδ
  have hWord : ∀ᵐ ω ∂P, ∀ v, F v ω = chain v ω := by
    filter_upwards [hA] with ω hω v
    let K := angledHeatPath4 L (u v) (m v) cut
    have hK : Measurable K := angledHeatPath4_measurable L (hu v) (huRe v) (m v) cut
    have hKI : Integrable K := angledHeatPath4_integrable L (hu v) (huRe v) (m v) cut
    change uvConvolution volume H hHI (uvPathProfile volume K hKI (A ω) 1 (f v) (ℓ v) (w v)) (x v) = _
    rw [uvSmoothedWord_eq_orderedIntegral volume H K hH hK hHI hKI (A ω) (f v) (ℓ v) (w v) (x v), ← volume_pi]
    unfold chain uvDependentMollifiedChain
    apply integral_congr_ae
    exact .of_forall fun q => by
      have hProd : (∏ j ∈ uvGaussianPositions (w v), A ω (q j)) =
          ((∏ i ∈ s.filter (fun i => slot i = v), ξ (uvDependentChainPoint slot pts v i q) ω : ℝ) : ℂ) := by
        change _ = ((∏ i ∈ (uvOrderedFamilyGaussianPositions ℓ w).filter (fun i => i.1 = v),
          ξ (uvDependentChainPoint slot pts v i q) ω : ℝ) : ℂ)
        rw [← wilsonSectorGaussianPositions_fiber, Finset.prod_map, Complex.ofReal_prod]
        apply prod_congr rfl
        intro j _
        have hSame := uvDependentChainPoint_same slot pts (⟨v,j⟩ : UVChainInsertion ℓ) q
        change A ω (q j) = (ξ (uvDependentChainPoint slot pts v ⟨v,j⟩ q) ω : ℂ)
        rw [hSame]
        exact hω (q j)
      rw [uvOrderedWordAmplitude_eq_gaussianPositions, hf, hProd]
      change ((H (x v - q 0) * ∏ j : Fin (ℓ v), K (q j.castSucc - q j.succ)) * _) * H (z v - q (Fin.last (ℓ v))) = _
      simp only [amp, wilsonChainHeatAmplitude4, H, K]
      ring
  have hCon := uvDependentMollifiedChain_cumulant_connected (Z := Z) W hφM hB ξ hξ hVersion root slot pts
    (fun i => measurable_pi_apply i.2) s amp
    (fun v => wilsonChainHeatAmplitude4_measurable L (hu v) (huRe v) (m v) δ cut (x v) (z v) (ℓ v))
    (fun v => wilsonChainHeatAmplitude4_integrable L (hu v) (huRe v) (m v) hδ cut (x v) (z v) (ℓ v))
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

section Coefficients
/-- The connected Wick integral with its true dependent insertion spaces and
    physical boundary heat, propagator, and covariance factors. -/
def wilsonSectorCutoffConnectedPhysicalWord4 {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
    (u m : V → ℂ) (δ cut : ℝ) (x z : V → PAMTorus L) (φ : Coordinates 4 → ℝ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder ℓ) : ℂ :=
  letI := ord
  ∫ a : ∀ v, Fin (ℓ v + 1) → PAMTorus L,
    (∏ v, wilsonChainHeatAmplitude4 L (u v) (m v) δ cut (x v) (z v) (ℓ v) (a v)) *
    ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
      (p.map (fun e => physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type} [Fintype V] {L B : ℝ} [Fact (0 < L)]

noncomputable local instance sectorCutoffCoefficientPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance sectorCutoffCoefficientBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- Cumulants of arbitrary retained coefficients of the actual smoothed UV
    vertices. The expansion keeps each slot's separate degree, operator
    parameters, boundary points, and true Gaussian insertion positions. -/
theorem wilsonSectorCutoffSmoothedCoefficient_cumulant_connected (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    (x z : V → PAMTorus L) (f : V → C(PAMTorus L, ℂ))
    (hf : ∀ v a, f v a = (compactTorusHeat4 L δ (z v - a) : ℂ))
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V)
    (ord : ∀ ℓ : V → ℕ, LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder) :
    uvOrderedCumulant P (fun v ω => wilsonAritySmoothedCoefficient4 hδ (hu v) (huRe v) (m v) cut
      (G v) (Q v) (M v) (r v) (A ω) (f v) (x v)) =
      ∑ a : ∀ v, UVWordIndex (M v),
        (∏ v, uvArityWordCoefficient (G v) (Q v) (r v) (a v)) *
          wilsonSectorCutoffConnectedPhysicalWord4 u m δ cut x z φ root (fun v => (a v).1) (fun v => (a v).2)
            (ord (fun v => (a v).1)) := by
  let J (v : V) := UVWordIndex (M v)
  letI (v : V) : Inhabited (J v) := ⟨⟨0, fun _ => false⟩⟩
  let c (v : V) (a : J v) := uvArityWordCoefficient (G v) (Q v) (r v) a
  let Y (v : V) (a : J v) (ω : Ω) :=
    wilsonAritySmoothedWord4 hδ (hu v) (huRe v) (m v) cut (A ω) (f v) a.1 a.2 (x v)
  let X (v : V) (a : J v) (ω : Ω) := c v a * Y v a ω
  have hExpand (v : V) (ω : Ω) : wilsonAritySmoothedCoefficient4 hδ (hu v) (huRe v) (m v) cut
      (G v) (Q v) (M v) (r v) (A ω) (f v) (x v) = ∑ a : J v, X v a ω :=
    wilsonAritySmoothedCoefficient4_words hδ (hu v) (huRe v) (m v) cut (hG v) (hQ v) (M v) (r v) (A ω) (f v) (x v)
  simp_rw [hExpand]
  have hWick (a : ∀ v, J v) :
      (∀ (p : Setoid V) (b : Quotient p), Integrable (fun ω => ∏ v : UVDependentBlock p b, Y v.1 (a v.1) ω) P) ∧
      uvOrderedCumulant P (fun v ω => Y v (a v) ω) =
        wilsonSectorCutoffConnectedPhysicalWord4 u m δ cut x z φ root (fun v => (a v).1) (fun v => (a v).2)
          (ord (fun v => (a v).1)) := by
    letI := ord (fun v => ((a v).1 : ℕ))
    exact wilsonSectorCutoffSmoothedWord_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA
      u m hu huRe hδ cut x z f hf (fun v => (a v).1) (fun v => (a v).2) root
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


end Coefficients

section Stationarity

variable {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
local notation "T" => PAMTorus L

private theorem sectorCutoffChainTranslate_preserving (ℓ : V → ℕ) (b : T) :
    MeasurePreserving (MeasurableEquiv.addLeft (fun v (_ : Fin (ℓ v + 1)) ↦ b)) :=
  volume_preserving_pi (fun _ ↦ volume_preserving_pi (fun _ ↦
    measurePreserving_add_left (volume : Measure T) b))

/-- Every connected multilabel Wick profile is invariant under simultaneous
translation of every exterior endpoint. Internal coordinates are changed
in the full dependent Haar product and all edge differences are preserved. -/
theorem wilsonSectorCutoffConnectedPhysicalWord4_stationary
    (u m : V → ℂ) (δ cut : ℝ) (x z : V → T) (φ : Coordinates 4 → ℝ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) (b : T) :
    wilsonSectorCutoffConnectedPhysicalWord4 u m δ cut (fun v ↦ b + x v) (fun v ↦ b + z v) φ root ℓ w ord =
      wilsonSectorCutoffConnectedPhysicalWord4 u m δ cut x z φ root ℓ w ord := by
  unfold wilsonSectorCutoffConnectedPhysicalWord4
  dsimp only
  rw [← (sectorCutoffChainTranslate_preserving ℓ b).integral_comp']
  apply integral_congr_ae
  refine .of_forall fun q ↦ ?_
  change ((∏ v, wilsonChainHeatAmplitude4 L (u v) (m v) δ cut (b + x v) (b + z v) (ℓ v)
      (fun j ↦ b + q v j)) *
    ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p ↦ ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
      (p.map (fun e ↦ physicalUVCovariance4 L φ ((b + q e.1.1 e.1.2) - (b + q e.2.1 e.2.2)))).prod) = _
  simp only [wilsonChainHeatAmplitude4_translate, add_sub_add_left_eq_sub]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

/-- The stationary density defined on the actual continuous sample,
evaluated at all exterior endpoints before taking an anchored slice. -/
def wilsonSectorCutoffWhiteEndpointCumulant
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re)
    {δ : ℝ} (hδ : 0 < δ) (cut : ℝ) (G Q : V → ℂ[X]) (M r : V → ℕ)
    (A : Ω → C(T, ℂ)) (z : V × Bool → T) : ℂ :=
  uvOrderedCumulant P (fun v ω ↦ wilsonAritySmoothedCoefficient4 hδ (hu v) (huRe v) (m v) cut
    (G v) (Q v) (M v) (r v) (A ω) (uvArityRightHeatProfile4 hδ (z (v, true))) (z (v, false)))

set_option maxHeartbeats 600000 in
/-- The all-arity stochastic coefficient has the stationarity required
by the complete anchored Haar source bounds. -/
theorem wilsonSectorCutoffWhiteEndpointCumulant_stationary (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V) (b : T) (z : V × Bool → T) :
    wilsonSectorCutoffWhiteEndpointCumulant (P := P) u m hu huRe hδ cut G Q M r A (fun e ↦ b + z e) =
      wilsonSectorCutoffWhiteEndpointCumulant (P := P) u m hu huRe hδ cut G Q M r A z := by
  have hExpand (y : V × Bool → T) :=
    wilsonSectorCutoffSmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA u m hu huRe hδ cut
      (fun v ↦ y (v, false)) (fun v ↦ y (v, true)) (fun v ↦ uvArityRightHeatProfile4 hδ (y (v, true)))
      (fun _ _ ↦ rfl) hG hQ M r root
  unfold wilsonSectorCutoffWhiteEndpointCumulant
  rw [hExpand (fun e ↦ b + z e), hExpand z]
  apply Finset.sum_congr rfl
  intro a ha
  rw [wilsonSectorCutoffConnectedPhysicalWord4_stationary]


end Stationarity
end PAM4D
