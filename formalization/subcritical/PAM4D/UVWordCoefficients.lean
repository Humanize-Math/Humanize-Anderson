import PAM4D.DiagramCount
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff

open Finset Polynomial
open scoped BigOperators Polynomial

namespace PAM4D

/-- The set of positions at which an ordered word takes a Gaussian insertion. -/
def uvGaussianPositions {n : ℕ} (w : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => w i = false)

theorem uvBareVertexCount_eq_card (j : ℕ) (w : Fin (j + 1) → Bool) :
    uvBareVertexCount j w = (univ.filter (fun i => w i = true)).card := by
  have hCount : uvBareVertexCount j w = ∑ i, if w i = true then (1 : ℕ) else 0 := by
    induction j with
    | zero =>
      change (if w 0 then 1 else 0) = ∑ i : Fin 1, if w i = true then (1 : ℕ) else 0
      rw [Fin.sum_univ_one]
    | succ j ih =>
      rw [uvBareVertexCount, Fin.sum_univ_succ, ih]
      rfl
  exact hCount.trans (by simpa only [Nat.cast_id] using Finset.sum_boole (α := ℕ) (fun i => w i = true) univ)

theorem uvGaussianPositions_card_add_bare (j : ℕ) (w : Fin (j + 1) → Bool) :
    (uvGaussianPositions w).card + uvBareVertexCount j w = j + 1 := by
  rw [uvBareVertexCount_eq_card, uvGaussianPositions]
  have hComplement : univ.filter (fun i => w i = true) = univ.filter (fun i => ¬w i = false) := by
    ext i
    cases w i <;> simp
  rw [hComplement, filter_card_add_filter_neg_card_eq_card, card_univ, Fintype.card_fin]

section OperatorPolynomials

variable {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]

private theorem uvScalarPolynomial_commute (p : 𝕜[X]) (P : R[X]) :
    Commute (p.map (algebraMap 𝕜 R)) P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add]
    exact hp.add_left hq
  | monomial n a =>
    rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial]
    have hC : Commute (C (algebraMap 𝕜 R a)) P := Algebra.commutes a P
    exact hC.mul_left (commute_X_pow P n)

private theorem uvInsertionScalar_eq_pow (G Q : 𝕜[X]) (j : ℕ) (w : Fin (j + 1) → Bool) :
    (∏ i, uvChoosePotential G Q (w i)) =
      G ^ (uvGaussianPositions w).card * Q ^ uvBareVertexCount j w := by
  rw [uvBareVertexCount_eq_card, uvGaussianPositions, ← Finset.prod_filter_mul_prod_filter_not univ
    (fun i => w i = false) (fun i => uvChoosePotential G Q (w i))]
  have hComplement : univ.filter (fun i => ¬w i = false) = univ.filter (fun i => w i = true) := by
    ext i
    cases w i <;> simp
  rw [hComplement]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; rfl
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; rfl

/-- Factor the scalar generating polynomial out of the ordered operator
    chain. The propagator and the potential operators may fail to commute. -/
theorem uvPotentialWord_polynomial_factor (A B K : R) (G Q : 𝕜[X]) (j : ℕ)
    (w : Fin (j + 1) → Bool) :
    uvPotentialWord (C A * G.map (algebraMap 𝕜 R)) (C B * Q.map (algebraMap 𝕜 R)) (C K) j w =
      C (uvPotentialWord A B K j w) *
        (G ^ (uvGaussianPositions w).card * Q ^ uvBareVertexCount j w).map (algebraMap 𝕜 R) := by
  simp only [← uvInsertionScalar_eq_pow]
  have hHead (b : Bool) : uvChoosePotential (C A * G.map (algebraMap 𝕜 R))
      (C B * Q.map (algebraMap 𝕜 R)) b =
        C (uvChoosePotential A B b) * (uvChoosePotential G Q b).map (algebraMap 𝕜 R) := by
    cases b <;> rfl
  induction j with
  | zero =>
    have hProd : (∏ i : Fin (0 + 1), uvChoosePotential G Q (w i)) = uvChoosePotential G Q (w 0) :=
      Fin.prod_univ_one _
    simp only [uvPotentialWord, hProd, hHead]
  | succ j ih =>
    have hProd : (∏ i : Fin (j + 1 + 1), uvChoosePotential G Q (w i)) =
        uvChoosePotential G Q (w 0) * ∏ i : Fin (j + 1), uvChoosePotential G Q (Fin.tail w i) :=
      Fin.prod_univ_succ _
    rw [uvPotentialWord, uvPotentialWord, hHead, ih (Fin.tail w), hProd, Polynomial.map_mul]
    simp only [Polynomial.C_mul]
    let a : R[X] := C (uvChoosePotential A B (w 0))
    let k : R[X] := C K
    let t : R[X] := C (uvPotentialWord A B K j (Fin.tail w))
    let p : R[X] := (uvChoosePotential G Q (w 0)).map (algebraMap 𝕜 R)
    let q : R[X] := (∏ i : Fin (j + 1), uvChoosePotential G Q (Fin.tail w i)).map (algebraMap 𝕜 R)
    change (a * p) * k * (t * q) = (a * k * t) * (p * q)
    calc
      _ = a * (p * (k * t)) * q := by simp only [mul_assoc]
      _ = a * ((k * t) * p) * q := by rw [(uvScalarPolynomial_commute _ (k * t)).eq]
      _ = _ := by simp only [mul_assoc]

/-- The degree coefficient acts by scalar multiplication on the actual
    ordered operator word, with the original operator order unchanged. -/
theorem uvPotentialWord_polynomial_coeff (A B K : R) (G Q : 𝕜[X]) (j : ℕ)
    (w : Fin (j + 1) → Bool) (n : ℕ) :
    (uvPotentialWord (C A * G.map (algebraMap 𝕜 R)) (C B * Q.map (algebraMap 𝕜 R)) (C K) j w).coeff n =
      (G ^ (uvGaussianPositions w).card * Q ^ uvBareVertexCount j w).coeff n • uvPotentialWord A B K j w := by
  rw [uvPotentialWord_polynomial_factor, coeff_C_mul, coeff_map, Algebra.smul_def]
  exact (Algebra.commutes _ _).symm

/-- The degree coefficient of the finite vertex is an exact finite sum of
    ordered spatial words weighted by the two insertion-count powers. -/
theorem uvFiniteVertex_polynomial_coeff (A B K : R) (G Q : 𝕜[X]) (n M : ℕ) :
    (finiteVertex (M + 1) (C A * G.map (algebraMap 𝕜 R) + C B * Q.map (algebraMap 𝕜 R)) (C K)).coeff n =
      ∑ j ∈ range (M + 1), ∑ w : Fin (j + 1) → Bool,
        (G ^ (uvGaussianPositions w).card * Q ^ uvBareVertexCount j w).coeff n • uvPotentialWord A B K j w := by
  rw [uvFiniteVertex_words]
  simp_rw [Polynomial.finset_sum_coeff, uvPotentialWord_polynomial_coeff]

theorem uvInsertionScalar_vanishesBelow {G Q : 𝕜[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q)
    (j : ℕ) (w : Fin (j + 1) → Bool) :
    VanishesBelow ((uvGaussianPositions w).card + 2 * uvBareVertexCount j w)
      (G ^ (uvGaussianPositions w).card * Q ^ uvBareVertexCount j w) := by
  simpa only [Nat.mul_one, Nat.mul_comm 2] using
    (hG.pow (uvGaussianPositions w).card).mul (hQ.pow (uvBareVertexCount j w))

/-- Restricting to a retained coefficient enforces the paper's `b+2d`
    cutoff on the actual Gaussian positions and deterministic insertions. -/
theorem uvFiniteVertex_polynomial_coeff_cutoff (A B K : R) {G Q : 𝕜[X]}
    (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q) (n M : ℕ) :
    (finiteVertex (M + 1) (C A * G.map (algebraMap 𝕜 R) + C B * Q.map (algebraMap 𝕜 R)) (C K)).coeff n =
      ∑ j ∈ range (M + 1), ∑ w : Fin (j + 1) → Bool,
        if (uvGaussianPositions w).card + 2 * uvBareVertexCount j w ≤ n then
          (G ^ (uvGaussianPositions w).card * Q ^ uvBareVertexCount j w).coeff n • uvPotentialWord A B K j w
        else 0 := by
  rw [uvFiniteVertex_polynomial_coeff]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro w _
  split
  · rfl
  · rw [uvInsertionScalar_vanishesBelow hG hQ j w n (by omega), zero_smul]

end OperatorPolynomials

section SmoothedPolynomialVertex

open scoped ContinuousMap
open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
  [AddCommGroup X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)

/-- Approximate the finite vertex degree by degree after exterior heat
    smoothing. The bare scalar polynomial multiplies the identity at its
    insertion positions and no randomness remains in its coefficient. -/
theorem uvSmoothedVertex_polynomial_coeff (K L : X → ℂ) (hK : Integrable K μ) (hL : Integrable L μ)
    (A f : C(X, ℂ)) {G Q : ℂ[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q)
    (n M : ℕ) (x : X) :
    uvConvolution μ L hL ((finiteVertex (M + 1)
      (C (uvMultiplication A) * G.map (algebraMap ℂ (Module.End ℂ C(X, ℂ))) +
        (-Q).map (algebraMap ℂ (Module.End ℂ C(X, ℂ))))
      (C (uvConvolution μ K hK))).coeff n f) x =
      ∑ j ∈ range (M + 1), ∑ w : Fin (j + 1) → Bool,
        if (uvGaussianPositions w).card + 2 * uvBareVertexCount j w ≤ n then
          (G ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount j w).coeff n *
            ∫ y, L y * (uvPathProfile μ K hK A 1 f j w) (x - y) ∂μ
        else 0 := by
  have hQneg : VanishesBelow 2 (-Q) := by
    intro r hr
    rw [coeff_neg, hQ r hr, neg_zero]
  have hId : uvMultiplication (1 : C(X, ℂ)) = (1 : Module.End ℂ C(X, ℂ)) := by
    ext g y
    simp [uvMultiplication]
  have h := uvFiniteVertex_polynomial_coeff_cutoff (uvMultiplication A) (uvMultiplication (1 : C(X, ℂ)))
    (uvConvolution μ K hK) hG hQneg n M
  rw [hId, map_one, one_mul] at h
  rw [h]
  simp only [LinearMap.sum_apply, map_sum, ContinuousMap.sum_apply]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro w _
  split
  · rw [← hId, LinearMap.smul_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      uvPotentialWord_apply_path]
    rfl
  · simp

end SmoothedPolynomialVertex

section DiagramWords

variable {K : Type*} [Fintype K] [DecidableEq K] (ℓ : K → ℕ)

/-- Restrict the selected Gaussian positions to one ordered chain. -/
def uvChainWordOfGaussianPositions (s : Finset (UVChainInsertion ℓ)) (i : K) (z : Fin (ℓ i + 1)) : Bool :=
  decide (⟨i, z⟩ ∉ s)

theorem uvChainWordOfGaussianPositions_gaussian_card (s : Finset (UVChainInsertion ℓ)) :
    (∑ i, (uvGaussianPositions (uvChainWordOfGaussianPositions ℓ s i)).card) = s.card := by
  have hLocal (i : K) : (uvGaussianPositions (uvChainWordOfGaussianPositions ℓ s i)).card =
      ∑ z : Fin (ℓ i + 1), if (⟨i, z⟩ : UVChainInsertion ℓ) ∈ s then (1 : ℕ) else 0 := by
    have hSet : uvGaussianPositions (uvChainWordOfGaussianPositions ℓ s i) =
        univ.filter (fun z : Fin (ℓ i + 1) => (⟨i, z⟩ : UVChainInsertion ℓ) ∈ s) := by
      ext z
      simp [uvGaussianPositions, uvChainWordOfGaussianPositions]
    rw [hSet]
    simpa only [Nat.cast_id] using (Finset.sum_boole (α := ℕ) (fun z : Fin (ℓ i + 1) =>
      (⟨i, z⟩ : UVChainInsertion ℓ) ∈ s) univ).symm
  simp_rw [hLocal]
  rw [← Fintype.sum_sigma (fun p : UVChainInsertion ℓ => if p ∈ s then (1 : ℕ) else 0)]
  simpa only [Nat.cast_id, filter_mem_eq_inter, univ_inter] using
    Finset.sum_boole (α := ℕ) (fun p : UVChainInsertion ℓ => p ∈ s) univ

theorem uvChainWordOfGaussianPositions_bare_card (s : Finset (UVChainInsertion ℓ)) :
    (∑ i, uvBareVertexCount (ℓ i) (uvChainWordOfGaussianPositions ℓ s i)) =
      Fintype.card (UVChainInsertion ℓ) - s.card := by
  have hSplit : (∑ i, ((uvGaussianPositions (uvChainWordOfGaussianPositions ℓ s i)).card +
      uvBareVertexCount (ℓ i) (uvChainWordOfGaussianPositions ℓ s i))) = ∑ i, (ℓ i + 1) :=
    sum_congr rfl fun i _ => uvGaussianPositions_card_add_bare (ℓ i) _
  rw [sum_add_distrib, uvChainWordOfGaussianPositions_gaussian_card] at hSplit
  have hCard : Fintype.card (UVChainInsertion ℓ) = ∑ i, (ℓ i + 1) := by
    simp only [UVChainInsertion, Fintype.card_sigma, Fintype.card_fin]
  omega

/-- Reassembling the scalar factors over the chains gives the global scalar
    monomial of the actual set of Gaussian positions, before coefficient extraction. -/
theorem uvChainWordOfGaussianPositions_scalar_product {𝕜 : Type*} [CommSemiring 𝕜]
    (G Q : 𝕜[X]) (s : Finset (UVChainInsertion ℓ)) :
    (∏ i, G ^ (uvGaussianPositions (uvChainWordOfGaussianPositions ℓ s i)).card *
        Q ^ uvBareVertexCount (ℓ i) (uvChainWordOfGaussianPositions ℓ s i)) =
      G ^ s.card * Q ^ (Fintype.card (UVChainInsertion ℓ) - s.card) := by
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    uvChainWordOfGaussianPositions_gaussian_card, uvChainWordOfGaussianPositions_bare_card]

end DiagramWords

/-- The scalar polynomial multiplying any pairing at fixed insertion counts
    is `G^(2j) * (-Q)^d`. The choice of pairing creates no scalar multiplicity. -/
theorem uvActualDiagramIndex_scalar_product (G Q : ℂ[X]) {k j d : ℕ}
    (i : UVActualDiagramIndex (2 * j + d) k j) :
    let ℓ := uvCompositionChainLength i.1.1
    let w := uvChainWordOfGaussianPositions ℓ i.2.1.1
    (∏ v, G ^ (uvGaussianPositions (w v)).card * (-Q) ^ uvBareVertexCount (ℓ v) (w v)) =
      G ^ (2 * j) * (-Q) ^ d := by
  dsimp only
  rw [uvChainWordOfGaussianPositions_scalar_product, uvCompositionInsertion_card,
    (mem_powersetCard.mp i.2.1.2).2]
  congr 1
  exact congrArg (fun e : ℕ => (-Q) ^ e) (by omega)

/-- Coefficient ℓ¹ norm after retaining precisely the degrees at most `M`. -/
noncomputable def uvTruncatedCoefficientL1 (M : ℕ) (Q : ℂ[X]) : ℝ :=
  ∑ n ∈ range (M + 1), ‖Q.coeff n‖

theorem uvTruncatedCoefficientL1_nonneg (M : ℕ) (Q : ℂ[X]) : 0 ≤ uvTruncatedCoefficientL1 M Q :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem uvTruncatedCoefficientL1_mul (M : ℕ) (P Q : ℂ[X]) :
    uvTruncatedCoefficientL1 M (P * Q) ≤ uvTruncatedCoefficientL1 M P * uvTruncatedCoefficientL1 M Q := by
  let r := range (M + 1)
  let f (z : ℕ × ℕ) := ‖P.coeff z.1‖ * ‖Q.coeff z.2‖
  let d := r.sigma fun n => Finset.antidiagonal n
  let t := (r ×ˢ r).filter (fun z => z.1 + z.2 < M + 1)
  have hReindex : (∑ x ∈ d, f x.2) = ∑ z ∈ t, f z := by
    refine sum_bij (fun x _ => x.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨n, x, y⟩ h
      obtain ⟨hn, hxy⟩ := mem_sigma.mp h
      rw [mem_range] at hn
      simp only [Finset.mem_antidiagonal] at hxy
      change n < M + 1 at hn
      change x + y = n at hxy
      simp only [t, r, mem_filter, mem_product, mem_range]
      omega
    · rintro ⟨n, x⟩ hx ⟨m, y⟩ hy (hxy : x = y)
      subst y
      have hn := Finset.mem_antidiagonal.mp (mem_sigma.mp hx).2
      have hm := Finset.mem_antidiagonal.mp (mem_sigma.mp hy).2
      have e : n = m := hn.symm.trans hm
      subst m
      rfl
    · intro z hz
      have hzsum := (mem_filter.mp hz).2
      refine ⟨⟨z.1 + z.2, z⟩, ?_, rfl⟩
      exact mem_sigma.mpr ⟨mem_range.mpr hzsum, Finset.mem_antidiagonal.mpr rfl⟩
  calc
    _ ≤ ∑ n ∈ r, ∑ z ∈ Finset.antidiagonal n, f z := by
      apply sum_le_sum
      intro n _
      rw [coeff_mul]
      simpa only [f, norm_mul] using norm_sum_le (Finset.antidiagonal n) fun z => P.coeff z.1 * Q.coeff z.2
    _ = ∑ x ∈ d, f x.2 := sum_sigma' _ _ _
    _ = ∑ z ∈ t, f z := hReindex
    _ ≤ ∑ z ∈ r ×ˢ r, f z :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_product]
      simp_rw [f, ← mul_sum]
      exact (sum_mul _ _ _).symm

theorem uvTruncatedCoefficientL1_one (M : ℕ) : uvTruncatedCoefficientL1 M (1 : ℂ[X]) = 1 := by
  unfold uvTruncatedCoefficientL1
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [coeff_one, hj]
  · simp

theorem uvTruncatedCoefficientL1_pow (M n : ℕ) (P : ℂ[X]) :
    uvTruncatedCoefficientL1 M (P ^ n) ≤ uvTruncatedCoefficientL1 M P ^ n := by
  induction n with
  | zero => simp [uvTruncatedCoefficientL1_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (uvTruncatedCoefficientL1_mul M _ _).trans
      (mul_le_mul_of_nonneg_right ih (uvTruncatedCoefficientL1_nonneg M P))

theorem uvTruncatedCoefficientL1_neg (M : ℕ) (P : ℂ[X]) :
    uvTruncatedCoefficientL1 M (-P) = uvTruncatedCoefficientL1 M P := by
  simp [uvTruncatedCoefficientL1]

theorem uvTruncatedCoefficientL1_monomial_one_le (M : ℕ) (g : ℂ) :
    uvTruncatedCoefficientL1 M (monomial 1 g) ≤ ‖g‖ := by
  unfold uvTruncatedCoefficientL1
  by_cases h : 1 ∈ range (M + 1)
  · rw [sum_eq_single_of_mem 1 h]
    · simp
    · intro n _ hn
      simp [coeff_monomial, Ne.symm hn]
  · have hZero : (∑ n ∈ range (M + 1), ‖(monomial 1 g).coeff n‖) = 0 := by
      apply sum_eq_zero
      intro n hn
      have hne : 1 ≠ n := fun he => h (he.symm ▸ hn)
      simp [coeff_monomial, hne]
    rw [hZero]
    exact norm_nonneg _

/-- Bound the retained scalar factor by the majorant used in the signed
    cutoff sums. Each Wick pair supplies two factors of the linear vertex. -/
theorem uvActualDiagram_scalar_norm_bound (M j d : ℕ) (g : ℂ) (Q : ℂ[X]) {h q : ℝ}
    (hg : ‖g‖ ^ 2 ≤ h) (hQ : uvTruncatedCoefficientL1 M Q ≤ q) :
    uvTruncatedCoefficientL1 M ((monomial 1 g) ^ (2 * j) * (-Q) ^ d) ≤ h ^ j * q ^ d := by
  let G := monomial 1 g
  have hG : uvTruncatedCoefficientL1 M G ^ 2 ≤ h :=
    (pow_le_pow_left₀ (uvTruncatedCoefficientL1_nonneg M G) (uvTruncatedCoefficientL1_monomial_one_le M g) 2).trans hg
  have hb : uvTruncatedCoefficientL1 M (G ^ (2 * j)) ≤ h ^ j := by
    refine (uvTruncatedCoefficientL1_pow M _ _).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hG _
  have hd : uvTruncatedCoefficientL1 M ((-Q) ^ d) ≤ q ^ d := by
    refine (uvTruncatedCoefficientL1_pow M _ _).trans ?_
    rw [uvTruncatedCoefficientL1_neg]
    exact pow_le_pow_left₀ (uvTruncatedCoefficientL1_nonneg M Q) hQ _
  exact (uvTruncatedCoefficientL1_mul M _ _).trans
    (mul_le_mul hb hd (uvTruncatedCoefficientL1_nonneg M _) (pow_nonneg ((sq_nonneg _).trans hg) _))

theorem uvActualDiagram_scalar_coefficient_bound (M j d : ℕ) (g : ℂ) (Q : ℂ[X]) {h q : ℝ}
    (hg : ‖g‖ ^ 2 ≤ h) (hQ : uvTruncatedCoefficientL1 M Q ≤ q) {n : ℕ} (hn : n ≤ M) :
    ‖((monomial 1 g) ^ (2 * j) * (-Q) ^ d).coeff n‖ ≤ h ^ j * q ^ d :=
  (single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega : n < M + 1))).trans
    (uvActualDiagram_scalar_norm_bound M j d g Q hg hQ)

end PAM4D
