import PAM4D.UVDependentDiagramIntegration
import PAM4D.UVPhysicalPathWick

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators ENNReal Polynomial ContinuousMap Classical

noncomputable section

namespace PAM4D

theorem uvArityHeat_integrable {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ) :
    Integrable (fun y => (compactTorusHeat4 L δ y : ℂ)) := by
  by_contra hn
  have h : (∫ y, (compactTorusHeat4 L δ y : ℂ)) = 1 := by
    rw [integral_complex_ofReal, compactTorusHeat4_mass L hδ, Complex.ofReal_one]
  exact zero_ne_one (by simpa only [integral_undef hn] using h)

private theorem uvArityHaarNegInvariant (L : ℝ) [Fact (0 < L)] : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

/-- One actual finite smoothed operator word, with its scalar coefficient
    omitted and each bare insertion replaced by the identity. -/
def uvAritySmoothedWord4 {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (A f : C(PAMTorus L, ℂ)) (n : ℕ) (w : Fin (n + 1) → Bool) (x : PAMTorus L) : ℂ :=
  uvConvolution volume (fun y => (compactTorusHeat4 L δ y : ℂ)) (uvArityHeat_integrable hδ)
    (uvPathProfile volume (angledHeatPath4 L u m 1) (angledHeatPath4_integrable L hu huRe m 1) A 1 f n w) x

/-- One global set of Gaussian positions, retaining the slot of each insertion. -/
def uvOrderedFamilyGaussianPositions {V : Type} [Fintype V] (ℓ : V → ℕ)
    (w : ∀ v, Fin (ℓ v + 1) → Bool) : Finset (UVChainInsertion ℓ) :=
  univ.filter (fun i => w i.1 i.2 = false)

theorem uvOrderedFamilyGaussianPositions_fiber {V : Type} [Fintype V] (ℓ : V → ℕ)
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

noncomputable local instance uvPhysicalArityPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance uvPhysicalArityBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- Actual arbitrary-arity cumulant of fixed operator words, with the
    independent insertion space `Fin (ℓ v + 1) → torus` in each slot.
    The covariance is the periodized microscopic kernel, and only Wick lists
    connecting all chain slots enter. -/
theorem uvAritySmoothedWord_cumulant_connected (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (x z : V → PAMTorus L) (f : V → C(PAMTorus L, ℂ))
    (hf : ∀ v a, f v a = (compactTorusHeat4 L δ (z v - a) : ℂ)) (ℓ : V → ℕ)
    [LinearOrder (UVChainInsertion ℓ)] (w : ∀ v, Fin (ℓ v + 1) → Bool) (root : V) :
    let F (v : V) (ω : Ω) := uvAritySmoothedWord4 hδ hu huRe (m v) (A ω) (f v) (ℓ v) (w v) (x v)
    (∀ (p : Setoid V) (b : Quotient p), Integrable (fun ω => ∏ v : UVDependentBlock p b, F v.1 ω) P) ∧
    uvOrderedCumulant P F =
      ∫ a : ∀ v, Fin (ℓ v + 1) → PAMTorus L,
        (∏ v, uvPhysicalChainHeatAmplitude4 L u (m v) δ (x v) (z v) (ℓ v) (a v)) *
        ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
            (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
          (p.map (fun e => physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod := by
  let X := PAMTorus L
  let Z (v : V) := Fin (ℓ v + 1) → X
  let F (v : V) (ω : Ω) := uvAritySmoothedWord4 hδ hu huRe (m v) (A ω) (f v) (ℓ v) (w v) (x v)
  let slot (i : UVChainInsertion ℓ) := i.1
  let pts (i : UVChainInsertion ℓ) (a : Z (slot i)) := a i.2
  let s := uvOrderedFamilyGaussianPositions ℓ w
  let amp (v : V) := uvPhysicalChainHeatAmplitude4 L u (m v) δ (x v) (z v) (ℓ v)
  let chain := uvDependentMollifiedChain ξ slot pts s amp
  letI := uvArityHaarNegInvariant L
  let H (y : X) := (compactTorusHeat4 L δ y : ℂ)
  have hH : Measurable H := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L δ)
  have hHI : Integrable H := uvArityHeat_integrable hδ
  have hWord : ∀ᵐ ω ∂P, ∀ v, F v ω = chain v ω := by
    filter_upwards [hA] with ω hω v
    let K := angledHeatPath4 L u (m v) 1
    have hK : Measurable K := angledHeatPath4_measurable L hu huRe (m v) 1
    have hKI : Integrable K := angledHeatPath4_integrable L hu huRe (m v) 1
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
    (fun v => uvPhysicalChainHeatAmplitude4_measurable L hu huRe (m v) δ (x v) (z v) (ℓ v))
    (fun v => uvPhysicalChainHeatAmplitude4_integrable L hu huRe (m v) hδ (x v) (z v) (ℓ v))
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

end PAM4D
