import PAM4D.UVArityOrderedAnchored

open Finset MeasureTheory Polynomial
open scoped BigOperators Classical Polynomial ContinuousMap

noncomputable section

namespace PAM4D

section PolynomialDegree

variable {V : Type*} [Fintype V] {R : Type*} [CommSemiring R]

/-- Degree allocations to the separate arguments of a common-variable cumulant. -/
def uvDegreeAllocations (V : Type*) [Fintype V] (N : ℕ) : Finset (V → Fin (N + 1)) :=
  univ.filter (fun r => (∑ v, (r v : ℕ)) = N)

omit [Fintype V] in
private theorem uvProdMonomial (s : Finset V) (r : V → ℕ) (c : V → R) :
    (∏ v ∈ s, monomial (r v) (c v)) = monomial (∑ v ∈ s, r v) (∏ v ∈ s, c v) := by
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero_left]
  | insert v s hv ih =>
    rw [prod_insert hv, sum_insert hv, prod_insert hv, ih, monomial_mul_monomial]

/-- The degree coefficient of a finite product is the convolution over the
    degree allocations to its individual factors. -/
theorem uvCoeff_product_eq_degreeAllocations (p : V → R[X]) (N : ℕ) :
    (∏ v, p v).coeff N = ∑ r ∈ uvDegreeAllocations V N, ∏ v, (p v).coeff (r v) := by
  let t (v : V) := ∑ d : Fin (N + 1), monomial d.val ((p v).coeff d.val)
  have hTrunc (v : V) (d : ℕ) (hd : d ≤ N) : (t v).coeff d = (p v).coeff d := by
    let e : Fin (N + 1) := ⟨d,Nat.lt_succ_of_le hd⟩
    change (∑ a : Fin (N + 1), monomial a.val ((p v).coeff a.val)).coeff d = _
    rw [finset_sum_coeff, sum_eq_single e]
    · exact coeff_monomial_same d ((p v).coeff d)
    · intro a ha hne
      exact coeff_monomial_of_ne _ (fun h => hne (Fin.ext h))
    · simp
  have hProd (s : Finset V) : ∀ d ≤ N, (∏ v ∈ s, p v).coeff d = (∏ v ∈ s, t v).coeff d := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      intro d hd
      rw [prod_insert hv, prod_insert hv, coeff_mul, coeff_mul]
      apply sum_congr rfl
      intro q hq
      have h := mem_antidiagonal.mp hq
      rw [hTrunc v q.1 (by omega), ih q.2 (by omega)]
  rw [hProd univ N le_rfl]
  unfold t
  rw [Fintype.prod_sum, finset_sum_coeff]
  simp_rw [uvProdMonomial, coeff_monomial]
  exact (sum_filter _ _).symm

end PolynomialDegree

variable {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {n : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

/-- The degree-\(N\) coefficient of the common-variable cumulant is the
    connected anchored sum with a single coefficient of the scalar product
    per word. Each Gaussian and bare insertion contributes its own factor
    before the coefficient is extracted. -/
theorem uvAritySmoothedCoefficient_totalDegree_orderedAnchored (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (root : V × Bool) (ord : Fin n ≃ {e : V × Bool // e ≠ root}) (ζ : Fin n → PAMTorus L)
    (f : V → C(PAMTorus L, ℂ))
    (hf : ∀ v a, f v a = (compactTorusHeat4 L δ (uvArityEndpointAt root ord ζ (v,true) - a) : ℂ))
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M : V → ℕ) (N : ℕ)
    (pairOrder : ∀ ℓ : V → ℕ, LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder) :
    (∑ r ∈ uvDegreeAllocations V N,
      uvOrderedCumulant P (fun v ω => uvAritySmoothedCoefficient4 hδ hu huRe m (G v) (Q v) (M v) (r v)
        (A ω) (f v) (uvArityEndpointAt root ord ζ (v,false)))) =
      ∑ a : ∀ v, UVWordIndex (M v),
        (∏ v, G v ^ (uvGaussianPositions (a v).2).card * (-Q v) ^ uvBareVertexCount (a v).1 (a v).2).coeff N *
          (let ℓ (v : V) := ((a v).1 : ℕ)
           letI := pairOrder ℓ
           ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ (fun v => (a v).2))).filter
               (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root.1 v),
             uvArityOrderedPhysicalDiagram4 u m δ φ root ord ℓ p ζ) := by
  simp_rw [uvAritySmoothedCoefficient_cumulant_orderedAnchored hL W hφ hc hφM hB ξ hξ hVersion A hA
    hu huRe m hδ root ord ζ f hf hG hQ M _ pairOrder]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← sum_mul]
  congr 1
  rw [uvCoeff_product_eq_degreeAllocations]
  apply sum_congr rfl
  intro r hr
  apply prod_congr rfl
  intro v hv
  unfold uvArityWordCoefficient
  split_ifs with h
  · rfl
  · have hNeg : VanishesBelow 2 (-Q v) := by
      intro d hd
      rw [coeff_neg, hQ v d hd, neg_zero]
    exact (uvInsertionScalar_vanishesBelow (hG v) hNeg (a v).1 (a v).2 (r v) (Nat.lt_of_not_ge h)).symm

/-- In the common-coupling case a diagram with `j` pairs has exactly
    `2 * j` Gaussian factors. Every other insertion is bare. -/
theorem uvOrderedWickWord_scalar_product (G Q : ℂ[X]) (ℓ : V → ℕ)
    [LinearOrder (UVChainInsertion ℓ)] (w : ∀ v, Fin (ℓ v + 1) → Bool)
    {p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)}
    (hp : p ∈ diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)) :
    (∏ v, G ^ (uvGaussianPositions (w v)).card * (-Q) ^ uvBareVertexCount (ℓ v) (w v)) =
      G ^ (2 * p.length) * (-Q) ^ (Fintype.card (UVChainInsertion ℓ) - 2 * p.length) := by
  let s := uvOrderedFamilyGaussianPositions ℓ w
  have hw (v : V) : w v = uvChainWordOfGaussianPositions ℓ s v := by
    funext j
    cases h : w v j <;> simp [uvChainWordOfGaussianPositions, s, uvOrderedFamilyGaussianPositions, h]
  have hScalar := uvChainWordOfGaussianPositions_scalar_product ℓ G (-Q) s
  simp_rw [← hw] at hScalar
  have hLength := diagramWickMatchingLists_length hp
  change 2 * p.length = s.card at hLength
  rw [← hLength] at hScalar
  exact hScalar

/-- The actual ordered Wick diagrams satisfy the total-degree cutoff
    `2*j + 2*d ≤ N` whenever their scalar coefficient at degree `N` is nonzero. -/
theorem uvOrderedWickWord_degree_cutoff {G Q : ℂ[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q)
    (ℓ : V → ℕ) [LinearOrder (UVChainInsertion ℓ)] (w : ∀ v, Fin (ℓ v + 1) → Bool)
    {p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)}
    (hp : p ∈ diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)) {N : ℕ}
    (hN : (∏ v, G ^ (uvGaussianPositions (w v)).card * (-Q) ^ uvBareVertexCount (ℓ v) (w v)).coeff N ≠ 0) :
    2 * p.length + 2 * (Fintype.card (UVChainInsertion ℓ) - 2 * p.length) ≤ N := by
  have hNeg : VanishesBelow 2 (-Q) := by
    intro d hd
    rw [coeff_neg, hQ d hd, neg_zero]
  have hCut := (hG.pow (2 * p.length)).mul (hNeg.pow (Fintype.card (UVChainInsertion ℓ) - 2 * p.length))
  rw [uvOrderedWickWord_scalar_product G Q ℓ w hp] at hN
  by_contra! h
  exact hN (hCut N (by simpa only [Nat.mul_one, Nat.mul_comm 2] using h))

end PAM4D
