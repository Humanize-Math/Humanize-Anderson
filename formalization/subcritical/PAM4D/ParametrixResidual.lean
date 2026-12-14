import PAM4D.RG

/-!
# Exact finite parametrix residual

The operator identity is proved in the polynomial algebra before evaluating
the formal coupling. The residual consists of the discarded coefficients
in the product of the potential with the retained parametrix.
-/

open Finset Polynomial
open scoped BigOperators Polynomial

noncomputable section

namespace PAM4D

variable {R : Type*} [Ring R]

/-- Retain all operator coefficients through degree `N`. -/
def retainedPolynomial (N : ℕ) (P : R[X]) : R[X] :=
  ∑ j ∈ range (N + 1), monomial j (P.coeff j)

theorem retainedPolynomial_coeff (N : ℕ) (P : R[X]) (d : ℕ) :
    (retainedPolynomial N P).coeff d = if d ≤ N then P.coeff d else 0 := by
  classical
  rw [retainedPolynomial, finset_sum_coeff]
  by_cases hd : d ≤ N
  · rw [if_pos hd, sum_eq_single_of_mem d (mem_range.mpr (by omega))]
    · simp
    · intro j _ hj
      simp [coeff_monomial, hj, Ne.symm hj]
  · rw [if_neg hd]
    apply sum_eq_zero
    intro j hj
    have hne : j ≠ d := by have := mem_range.mp hj; omega
    simp [coeff_monomial, hne, Ne.symm hne]

private def retainedPolynomialAddHom (N : ℕ) : R[X] →+ R[X] where
  toFun := retainedPolynomial N
  map_zero' := by ext d; simp [retainedPolynomial_coeff]
  map_add' P Q := by
    ext d
    simp only [retainedPolynomial_coeff, coeff_add]
    split_ifs <;> simp

private def discardedPolynomial (N : ℕ) : R[X] →+ R[X] := AddMonoidHom.id _ - retainedPolynomialAddHom N

private theorem discardedPolynomial_apply (N : ℕ) (P : R[X]) :
    discardedPolynomial N P = P - retainedPolynomial N P := rfl

private theorem discardedPolynomial_monomial (N d : ℕ) (a : R) :
    discardedPolynomial N (monomial d a) = if N < d then monomial d a else 0 := by
  rw [discardedPolynomial_apply]
  ext j
  by_cases hj : j = d
  · subst j
    simp only [coeff_sub, retainedPolynomial_coeff, coeff_monomial, if_pos rfl, coeff_zero]
    by_cases h : d ≤ N <;> simp [h, show N < d ↔ ¬d ≤ N by omega]
  · have hj' : d ≠ j := Ne.symm hj
    simp only [coeff_sub, retainedPolynomial_coeff, coeff_monomial, if_neg hj, if_neg hj', coeff_zero]
    split_ifs <;> simp [coeff_monomial, hj, hj']

/-- Multiplication by one insertion contributes just the coefficients
whose total degrees cross the parametrix cutoff. -/
theorem discardedMonomial_retainedPolynomial_eq (N d : ℕ) (a : R) (F : R[X]) :
    discardedPolynomial N (monomial d a * retainedPolynomial N F) =
      ∑ j ∈ (range (N + 1)).filter (fun j ↦ N < d + j), monomial (d + j) (a * F.coeff j) := by
  simp only [retainedPolynomial, mul_sum, monomial_mul_monomial, map_sum,
    discardedPolynomial_monomial, sum_filter]

/-- For arbitrary noncommuting coefficients the finite geometric vertex
parametrix has an exact left defect at the first discarded Neumann power. -/
theorem finiteResolvent_left_defect (N : ℕ) {A G U : R} (hAG : A * G = 1) :
    (A - U) * (G + G * finiteVertex N U G * G) = 1 - (U * G) ^ (N + 1) := by
  let X := U * G
  let L := neumann N X
  have he : 1 + L * X = neumann (N + 1) X := by
    dsimp only [L]
    rw [neumann, sum_mul]
    simp_rw [← pow_succ]
    rw [neumann, sum_range_succ']
    simp [add_comm]
  have hP : G + G * finiteVertex N U G * G = G * neumann (N + 1) X := by
    rw [← he]
    simp only [finiteVertex, L, X]
    noncomm_ring
  rw [hP, ← mul_assoc, sub_mul, hAG]
  unfold neumann
  rw [mul_neg_geom_sum]

/-- Truncating the parametrix in total degree cancels all retained powers
of the coupling. The part of `U * P` above the cutoff is exactly the error. -/
theorem retainedParametrix_left_residual (N : ℕ) {A G : R} (hAG : A * G = 1)
    (U : R[X]) (hU : VanishesBelow 1 U) :
    let F := C G + C G * finiteVertex N U (C G) * C G
    let P := retainedPolynomial N F
    (C A - U) * P = 1 - (U * P - retainedPolynomial N (U * P)) := by
  dsimp only
  let F := C G + C G * finiteVertex N U (C G) * C G
  let P := retainedPolynomial N F
  change (C A - U) * P = 1 - (U * P - retainedPolynomial N (U * P))
  have h := finiteResolvent_left_defect N (U := U) (show (C A : R[X]) * C G = 1 by rw [← C_mul, hAG, C_1])
  change (C A - U) * F = 1 - (U * C G) ^ (N + 1) at h
  have hZero (Q : R[X]) : VanishesBelow 0 Q := by simp [VanishesBelow]
  have hDiscard : VanishesBelow (N + 1) (P - F) := by
    intro d hd
    dsimp only [P]
    rw [coeff_sub, retainedPolynomial_coeff, if_pos (by omega), sub_self]
  have hSmall : VanishesBelow (N + 1) ((C A - U) * (P - F)) := by
    simpa only [Nat.zero_add] using (hZero (C A - U)).mul hDiscard
  have hv : VanishesBelow (N + 1) ((U * C G) ^ (N + 1)) := by
    simpa only [Nat.add_zero, Nat.mul_one] using (hU.mul (hZero (C G))).pow (N + 1)
  ext d
  simp only [sub_mul, coeff_sub, coeff_C_mul, retainedPolynomial_coeff]
  split_ifs with hd
  · have hh := congrArg (fun Q : R[X] ↦ Q.coeff d) h
    change ((C A - U) * F).coeff d = (1 - (U * C G) ^ (N + 1)).coeff d at hh
    rw [coeff_sub, hv d (by omega), sub_zero] at hh
    have hpd := hSmall d (by omega)
    rw [mul_sub, coeff_sub, sub_eq_zero] at hpd
    have h' : ((C A - U) * P).coeff d = (1 : R[X]).coeff d := hpd.trans hh
    simpa only [sub_mul, coeff_sub, coeff_C_mul, sub_self, sub_zero] using h'
  · have hp : P.coeff d = 0 := by dsimp only [P]; rw [retainedPolynomial_coeff, if_neg hd]
    have h1 : (1 : R[X]).coeff d = 0 := by simp [coeff_one, show d ≠ 0 by omega]
    rw [hp, h1, mul_zero, sub_zero]

/-- The residual of the numerical parametrix contains one last noise
insertion and the bare counterterm products above the cutoff. -/
theorem retainedParametrix_left_residual_noise_and_bare (N : ℕ) {A G : R} (hAG : A * G = 1)
    (X : R) (Q : Finset ℕ) (B : ℕ → R) (hQ : ∀ q ∈ Q, 0 < q) :
    let U : R[X] := monomial 1 X - ∑ q ∈ Q, monomial (2 * q) (B q)
    let F := C G + C G * finiteVertex N U (C G) * C G
    let P := retainedPolynomial N F
    (C A - U) * P = 1 - monomial (1 + N) (X * F.coeff N) +
      ∑ q ∈ Q, ∑ j ∈ (range (N + 1)).filter (fun j ↦ N < 2 * q + j),
        monomial (2 * q + j) (B q * F.coeff j) := by
  let U : R[X] := monomial 1 X - ∑ q ∈ Q, monomial (2 * q) (B q)
  let F := C G + C G * finiteVertex N U (C G) * C G
  let P := retainedPolynomial N F
  have hU : VanishesBelow 1 U := by
    intro d hd
    have hd0 : d = 0 := by omega
    subst d
    rw [show U = monomial 1 X - ∑ q ∈ Q, monomial (2 * q) (B q) from rfl, coeff_sub, finset_sum_coeff]
    have hS : (∑ q ∈ Q, (monomial (2 * q) (B q)).coeff 0) = 0 := by
      apply sum_eq_zero
      intro q hq
      simp [coeff_monomial, (hQ q hq).ne', Ne.symm (hQ q hq).ne']
    simp [hS]
  have h := retainedParametrix_left_residual N hAG U hU
  change (C A - U) * P = 1 - discardedPolynomial N (U * P) at h
  change (C A - U) * P = _
  rw [h, show U = monomial 1 X - ∑ q ∈ Q, monomial (2 * q) (B q) from rfl,
    sub_mul, sum_mul, map_sub, map_sum]
  simp_rw [show ∀ q, discardedPolynomial N (monomial (2 * q) (B q) * P) =
    ∑ j ∈ (range (N + 1)).filter (fun j ↦ N < 2 * q + j), monomial (2 * q + j) (B q * F.coeff j)
      from fun q ↦ discardedMonomial_retainedPolynomial_eq N (2 * q) (B q) F]
  have hLast : (range (N + 1)).filter (fun j ↦ N < 1 + j) = {N} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    omega
  rw [discardedMonomial_retainedPolynomial_eq N 1 X F, hLast, sum_singleton]
  abel

end PAM4D
