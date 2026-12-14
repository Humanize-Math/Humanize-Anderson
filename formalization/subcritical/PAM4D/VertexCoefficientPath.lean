import PAM4D.VertexPath

/-!
# Differentiation of the retained vertex coefficients

The propagator varies in its normed operator algebra. Polynomial coefficients
are differentiated individually, including when that algebra is noncommutative.
-/

open Finset Polynomial
open scoped BigOperators Polynomial

namespace PAM4D

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R] {s : 𝕜}

def CoefficientDerivative (P : 𝕜 → R[X]) (D : R[X]) (s : 𝕜) : Prop :=
  ∀ n : ℕ, HasDerivAt (fun v ↦ (P v).coeff n) (D.coeff n) s

private theorem coefficientDerivative_const (P : R[X]) :
    CoefficientDerivative (fun _ ↦ P) 0 s := by
  intro n
  simpa only [coeff_zero] using hasDerivAt_const s (P.coeff n)

private theorem coefficientDerivative_C {K : 𝕜 → R} {H : R} (h : HasDerivAt K H s) :
    CoefficientDerivative (fun v ↦ C (K v)) (C H) s := by
  intro n
  by_cases hn : n = 0
  · simpa only [hn, coeff_C_zero] using h
  · simpa only [coeff_C, if_neg hn] using hasDerivAt_const s (0 : R)

private theorem CoefficientDerivative.add {P Q : 𝕜 → R[X]} {A B : R[X]}
    (hP : CoefficientDerivative P A s) (hQ : CoefficientDerivative Q B s) :
    CoefficientDerivative (fun v ↦ P v + Q v) (A + B) s := by
  intro n
  simpa only [coeff_add] using (hP n).add (hQ n)

private theorem CoefficientDerivative.sub {P Q : 𝕜 → R[X]} {A B : R[X]}
    (hP : CoefficientDerivative P A s) (hQ : CoefficientDerivative Q B s) :
    CoefficientDerivative (fun v ↦ P v - Q v) (A - B) s := by
  intro n
  simpa only [coeff_sub] using (hP n).sub (hQ n)

private theorem CoefficientDerivative.mul {P Q : 𝕜 → R[X]} {A B : R[X]}
    (hP : CoefficientDerivative P A s) (hQ : CoefficientDerivative Q B s) :
    CoefficientDerivative (fun v ↦ P v * Q v) (A * Q s + P s * B) s := by
  intro n
  simp only [coeff_add, coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.sum (fun i _ ↦ (hP i.1).mul (hQ i.2))

private theorem coefficientDerivative_pow_exists {P : 𝕜 → R[X]} {A : R[X]}
    (hP : CoefficientDerivative P A s) (j : ℕ) :
    ∃ B, CoefficientDerivative (fun v ↦ (P v) ^ j) B s := by
  induction j with
  | zero => exact ⟨0, by simpa only [pow_zero] using coefficientDerivative_const (s := s) (1 : R[X])⟩
  | succ j ih =>
    obtain ⟨B, hB⟩ := ih
    exact ⟨_, by simpa only [pow_succ] using hB.mul hP⟩

/-- Exact quadratic flow of the retained coefficients of the actual finite
inverse. The coefficient below `N` is independent of the discarded tail. -/
theorem finiteVertex_coefficient_hasDerivAt {N n : ℕ} (hn : n < N)
    (U : R[X]) (hU : VanishesBelow 1 U) {K : 𝕜 → R} {H : R} (hK : HasDerivAt K H s) :
    HasDerivAt (fun v ↦ (finiteVertex N U (C (K v))).coeff n)
      ((finiteVertex N U (C (K s)) * C H * finiteVertex N U (C (K s))).coeff n) s := by
  let A (v : 𝕜) := U * C (K v)
  let V (v : 𝕜) := finiteVertex N U (C (K v))
  let L := neumann N (A s)
  have hA : CoefficientDerivative A (U * C H) s := by
    simpa only [A, zero_mul, zero_add] using
      (coefficientDerivative_const (s := s) U).mul (coefficientDerivative_C hK)
  have hSum (S : Finset ℕ) : ∃ D : R[X], CoefficientDerivative (fun v ↦ ∑ j ∈ S, (A v)^j * U) D s := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simpa only [sum_empty] using coefficientDerivative_const (s := s) (0 : R[X])⟩
    | @insert j S hj ih =>
      obtain ⟨D, hD⟩ := ih
      obtain ⟨B, hB⟩ := coefficientDerivative_pow_exists hA j
      refine ⟨B * U + D, ?_⟩
      simpa only [sum_insert hj, mul_zero, add_zero] using
        (hB.mul (coefficientDerivative_const (s := s) U)).add hD
  obtain ⟨D, hD⟩ : ∃ D : R[X], CoefficientDerivative V D s := by
    simpa only [V, finiteVertex_eq_sum, A] using hSum (range N)
  let E := (1 - A s) * D - (U * C H) * V s
  have hE : CoefficientDerivative (fun v ↦ (1 - A v) * V v) E s := by
    have hLeft := (coefficientDerivative_const (s := s) (1 : R[X])).sub hA
    simpa only [E, sub_eq_add_neg, zero_add, neg_mul, add_comm] using hLeft.mul hD
  have hVanish : VanishesBelow N E := by
    intro d hd
    have hConst : (fun v ↦ ((1 - A v) * V v).coeff d) = fun _ ↦ U.coeff d := by
      funext v
      have hEq : (1 - A v) * V v = U - (A v)^N * U := by
        change (1 - A v) * (neumann N (A v) * U) = _
        rw [← mul_assoc, neumann, mul_neg_geom_sum, sub_mul, one_mul]
      rw [hEq, coeff_sub, vertexTerm_vanishesBelow hU N d (by omega), sub_zero]
    exact (hE d).unique (hConst.symm ▸ hasDerivAt_const s (U.coeff d))
  have hTail : VanishesBelow N ((A s)^N * D) := by
    have hZero (P : R[X]) : VanishesBelow 0 P := by simp [VanishesBelow]
    have hPos : VanishesBelow 1 (A s) := by simpa only [A, Nat.add_zero] using hU.mul (hZero (C (K s)))
    simpa only [Nat.mul_one, Nat.add_zero] using (hPos.pow N).mul (hZero D)
  have hInv : L * (1 - A s) = 1 - (A s)^N := by
    dsimp only [L]
    rw [neumann, geom_sum_mul_neg]
  have hIdentity : D - V s * C H * V s = L * E + (A s)^N * D := by
    dsimp only [E]
    rw [mul_sub, ← mul_assoc L, hInv, sub_mul, one_mul]
    have hLeft : L * (U * C H * V s) = V s * C H * V s := by
      simp only [V, finiteVertex, A, L, mul_assoc]
    rw [hLeft]
    abel
  have hCorrection : VanishesBelow N (D - V s * C H * V s) := by
    rw [hIdentity]
    have hZero : VanishesBelow 0 L := by simp [VanishesBelow]
    have hProduct : VanishesBelow N (L * E) := by simpa only [Nat.zero_add] using hZero.mul hVanish
    exact hProduct.add hTail
  have hnEq : D.coeff n = (V s * C H * V s).coeff n :=
    sub_eq_zero.mp (by simpa only [coeff_sub] using hCorrection n hn)
  simpa only [hnEq, V] using hD n

private theorem coefficientDerivative_sum_exists {I : Type*} (S : Finset I) (F : I → 𝕜 → R[X])
    (hF : ∀ i ∈ S, ∃ D, CoefficientDerivative (F i) D s) :
    ∃ D, CoefficientDerivative (fun t ↦ ∑ i ∈ S, F i t) D s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simpa only [sum_empty] using coefficientDerivative_const (s := s) (0 : R[X])⟩
  | @insert j S hj ih =>
    obtain ⟨D, hD⟩ := ih (fun i hi ↦ hF i (mem_insert_of_mem hi))
    obtain ⟨E, hE⟩ := hF j (mem_insert_self _ _)
    exact ⟨E + D, by simpa only [sum_insert hj] using hE.add hD⟩

private theorem neumann_coefficient_hasDerivAt {N n : ℕ} (hn : n < N)
    (A : 𝕜 → R[X]) (D : R[X]) (hPos : ∀ t, VanishesBelow 1 (A t))
    (hA : CoefficientDerivative A D s) :
    let L (t : 𝕜) := neumann N (A t)
    HasDerivAt (fun t ↦ (L t).coeff n) ((L s * D * L s).coeff n) s := by
  intro L
  obtain ⟨B,hB⟩ : ∃ B, CoefficientDerivative L B s :=
    coefficientDerivative_sum_exists (range N) (fun j t ↦ (A t) ^ j)
      (fun j _ ↦ coefficientDerivative_pow_exists hA j)
  let E := (1 - A s) * B - D * L s
  have hE : CoefficientDerivative (fun t ↦ (1 - A t) * L t) E s := by
    simpa only [E, sub_eq_add_neg, zero_add, add_zero, neg_mul, add_comm] using
      ((coefficientDerivative_const (s := s) (1 : R[X])).sub hA).mul hB
  have hBelow (t : 𝕜) : VanishesBelow N ((A t) ^ N) := by
    simpa only [Nat.mul_one] using (hPos t).pow N
  have hEV : VanishesBelow N E := by
    intro j hj
    have hConst : (fun t ↦ ((1 - A t) * L t).coeff j) = fun _ ↦ (1 : R[X]).coeff j := by
      funext t
      have hMul : (1 - A t) * L t = 1 - (A t) ^ N := by dsimp only [L]; rw [neumann, mul_neg_geom_sum]
      rw [hMul, coeff_sub, hBelow t j hj, sub_zero]
    exact (hE j).unique (hConst.symm ▸ hasDerivAt_const s ((1 : R[X]).coeff j))
  have hInv : L s * (1 - A s) = 1 - (A s) ^ N := by dsimp only [L]; rw [neumann, geom_sum_mul_neg]
  have hErr : B - L s * D * L s = L s * E + (A s) ^ N * B := by
    dsimp only [E]
    rw [mul_sub, ← mul_assoc (L s), hInv, sub_mul, one_mul]
    noncomm_ring
  have hSmall : VanishesBelow N (B - L s * D * L s) := by
    rw [hErr]
    have hZero (Q : R[X]) : VanishesBelow 0 Q := by simp [VanishesBelow]
    have hLeft : VanishesBelow N (L s * E) := by simpa only [Nat.zero_add] using (hZero (L s)).mul hEV
    exact hLeft.add (by simpa only [Nat.add_zero] using (hBelow s).mul (hZero B))
  have hc : B.coeff n = (L s * D * L s).coeff n :=
    sub_eq_zero.mp (by simpa only [coeff_sub] using hSmall n hn)
  simpa only [hc] using hB n

/-- Differentiating a retained parametrix in the bare potential inserts the
marked operator between two copies of the same parametrix. -/
theorem finiteParametrix_coefficient_hasDerivAt_insertion {N n : ℕ} (hn : n < N)
    (G : R) (U : 𝕜 → R[X]) (D : R[X]) (hPos : ∀ t, VanishesBelow 1 (U t))
    (hU : CoefficientDerivative U D s) :
    let P (t : 𝕜) := C G * neumann N (U t * C G)
    HasDerivAt (fun t ↦ (P t).coeff n) ((P s * D * P s).coeff n) s := by
  intro P
  let A (t : 𝕜) := U t * C G
  let L (t : 𝕜) := neumann N (A t)
  have hA : CoefficientDerivative A (D * C G) s := by
    simpa only [A, mul_zero, add_zero] using hU.mul (coefficientDerivative_const (s := s) (C G))
  have hG : VanishesBelow 0 (C G : R[X]) := by simp [VanishesBelow]
  have hL : HasDerivAt (fun t ↦ (L t).coeff n) ((L s * (D * C G) * L s).coeff n) s :=
    neumann_coefficient_hasDerivAt hn A (D * C G) (fun t ↦ (hPos t).mul hG) hA
  have hEq : C G * (L s * (D * C G) * L s) = P s * D * P s := by
    dsimp only [P, L, A]
    noncomm_ring
  simpa only [P, L, A, ← hEq, coeff_C_mul] using hL.const_mul G

/-- The mass derivative of a retained parametrix is its negative square
with the derivative of the bare potential inserted between the two factors. -/
theorem finiteParametrix_coefficient_hasDerivAt_mass {N n : ℕ} (hn : n < N)
    (G : 𝕜 → R) (hG : HasDerivAt G (-(G s * G s)) s)
    (U : 𝕜 → R[X]) (D : R[X]) (hPos : ∀ t, VanishesBelow 1 (U t)) (hU : CoefficientDerivative U D s) :
    let P (t : 𝕜) := C (G t) * neumann N (U t * C (G t))
    HasDerivAt (fun t ↦ (P t).coeff n) ((P s * (D - 1) * P s).coeff n) s := by
  intro P
  let Cg : R[X] := C (G s)
  let A (t : 𝕜) := U t * C (G t)
  let L (t : 𝕜) := neumann N (A t)
  have hZero (Q : R[X]) : VanishesBelow 0 Q := by simp [VanishesBelow]
  have hAg (t : 𝕜) : VanishesBelow 1 (A t) := (hPos t).mul (hZero _)
  let Dₐ := D * Cg - U s * Cg * Cg
  have hA : CoefficientDerivative A Dₐ s := by
    simpa only [A, Dₐ, Cg, C_neg, C_mul, mul_neg, sub_eq_add_neg, mul_assoc] using
      hU.mul (coefficientDerivative_C hG)
  have hL : HasDerivAt (fun t ↦ (L t).coeff n) ((L s * Dₐ * L s).coeff n) s :=
    neumann_coefficient_hasDerivAt hn A Dₐ hAg hA
  have hIdentity : P s * (D - 1) * P s - (-(Cg * Cg) * L s + Cg * (L s * Dₐ * L s)) =
      Cg * (A s) ^ N * Cg * L s := by
    have hLA : L s * A s = L s - 1 + (A s) ^ N := by
      have h : L s * (1 - A s) = 1 - (A s) ^ N := by dsimp only [L]; rw [neumann, geom_sum_mul_neg]
      rw [mul_sub, mul_one] at h
      calc
        _ = L s - (L s - L s * A s) := by abel
        _ = L s - (1 - (A s) ^ N) := by rw [h]
        _ = _ := by abel
    change (Cg * L s) * (D - 1) * (Cg * L s) - (-(Cg * Cg) * L s + Cg * (L s * Dₐ * L s)) = _
    dsimp only [Dₐ]
    calc
      _ = Cg * (L s * A s + 1 - L s) * Cg * L s := by dsimp only [A, Cg]; noncomm_ring
      _ = _ := by rw [hLA]; noncomm_ring
  have hTail : VanishesBelow N (Cg * (A s) ^ N * Cg * L s) := by
    have h := (((hZero Cg).mul ((hAg s).pow N)).mul (hZero Cg)).mul (hZero (L s))
    simpa only [Nat.mul_one, Nat.zero_add, Nat.add_zero] using h
  have hCoef : (P s * (D - 1) * P s).coeff n = (-(Cg * Cg) * L s + Cg * (L s * Dₐ * L s)).coeff n := by
    apply sub_eq_zero.mp
    rw [← coeff_sub, hIdentity]
    exact hTail n hn
  rw [hCoef]
  simpa only [P, L, A, coeff_add, coeff_C_mul, Cg, ← C_mul, ← C_neg] using hG.mul hL

/-- The degree-one perturbation corresponding to translating the sample
in one white-noise coordinate. -/
theorem finiteParametrix_coefficient_hasDerivAt_linearInsertion {N n : ℕ} (hn : n < N)
    (G : R) (U : R[X]) (hU : VanishesBelow 1 U) (B : R) :
    let P (t : 𝕜) := C G * neumann N ((U + monomial 1 (t • B)) * C G)
    HasDerivAt (fun t ↦ (P t).coeff n) ((P s * monomial 1 B * P s).coeff n) s := by
  intro P
  have hMon (t : 𝕜) : VanishesBelow 1 (monomial 1 (t • B)) := by
    intro d hd
    have he : d = 0 := by omega
    simp [he]
  have hD : CoefficientDerivative (fun t : 𝕜 ↦ monomial 1 (t • B)) (monomial 1 B) s := by
    intro d
    by_cases hd : d = 1
    · subst d
      simpa only [coeff_monomial, if_pos rfl, one_smul] using (hasDerivAt_id s).smul_const B
    · simpa only [coeff_monomial, if_neg (Ne.symm hd)] using hasDerivAt_const s (0 : R)
  exact finiteParametrix_coefficient_hasDerivAt_insertion hn G (fun t : 𝕜 ↦ U + monomial 1 (t • B))
    (monomial 1 B) (fun t ↦ hU.add (hMon t))
    (by simpa only [zero_add] using (coefficientDerivative_const (s := s) U).add hD)

end PAM4D
