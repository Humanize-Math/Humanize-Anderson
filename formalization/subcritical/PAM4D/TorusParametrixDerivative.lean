import PAM4D.TorusNumericalParametrix
import PAM4D.TorusFreeMassDerivative
import PAM4D.VertexCoefficientPath

/-!
# Scalar mass and constant-potential derivatives of the numerical parametrix
-/

open Filter Finset Polynomial
open scoped BigOperators Polynomial Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

theorem torusParametrixPolynomial_eq_neumann (N : ℕ) (G : PhysicalTorusOperator L)
    (U : (PhysicalTorusOperator L)[X]) :
    torusParametrixPolynomial N G U = C G * neumann (N + 1) (U * C G) := by
  rw [torusParametrixPolynomial, finiteVertex_eq_sum, neumann, Finset.sum_range_succ']
  simp only [mul_one, pow_zero, pow_succ]
  congr 1
  exact add_comm _ _

theorem torusPotentialPolynomial_vanishesBelow (X : PhysicalTorusOperator L) (Q : Finset ℕ)
    (B : ℕ → PhysicalTorusOperator L) (hQ : ∀ q ∈ Q, 0 < q) :
    VanishesBelow 1 (torusPotentialPolynomial X Q B) := by
  intro j hj
  have he : j = 0 := by omega
  subst j
  rw [torusPotentialPolynomial, coeff_sub, coeff_monomial, finset_sum_coeff, if_neg (by decide : 1 ≠ 0)]
  simp only [zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  rw [coeff_monomial, if_neg (by have := hQ q hq; omega)]

private theorem scalarPolynomial_commutes {R : Type*} [Ring R] [Algebra ℂ R] (p : ℂ[X]) (A : R[X]) :
    Commute (p.map (algebraMap ℂ R)) A := by
  apply Polynomial.ext
  intro j
  simp only [coeff_mul, coeff_map]
  calc
    _ = ∑ i ∈ antidiagonal j, A.coeff i.2 * algebraMap ℂ R (p.coeff i.1) :=
      Finset.sum_congr rfl fun i _ ↦ Algebra.commutes _ _
    _ = _ := Finset.Nat.sum_antidiagonal_swap (f := fun i ↦ A.coeff i.1 * algebraMap ℂ R (p.coeff i.2))

/-- The polynomial finite parametrix with a mass-dependent scalar counterterm. -/
def torusMassParametrix (N : ℕ) (X : PhysicalTorusOperator L) (Q : Finset ℕ)
    (B : ℕ → ℂ → ℂ) (m : ℂ) : (PhysicalTorusOperator L)[X] :=
  torusParametrixPolynomial N (torusFreeMassResolvent m)
    (torusPotentialPolynomial X Q (fun q ↦ algebraMap ℂ _ (B q m)))

/-- The derivative of the scalar part of the renormalized mass coordinate. -/
def torusMassWardFactor (Q : Finset ℕ) (D : ℕ → ℂ) : ℂ[X] :=
  1 + ∑ q ∈ Q, monomial (2 * q) (D q)

theorem torusMassParametrix_coeff_hasDerivAt (N j : ℕ) (hj : j ≤ N)
    (X : PhysicalTorusOperator L) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q)
    (B : ℕ → ℂ → ℂ) (B' : ℕ → ℂ) {m : ℂ} (hm : 0 < m.re)
    (hB : ∀ q ∈ Q, HasDerivAt (B q) (B' q) m) :
    let F (z : ℂ) := torusMassParametrix N X Q B z
    let Z := torusMassWardFactor Q B'
    HasDerivAt (fun z ↦ (F z).coeff j)
      (-((Z.map (algebraMap ℂ (PhysicalTorusOperator L))) * (F m) ^ 2).coeff j) m := by
  intro F Z
  let R := PhysicalTorusOperator L
  let D : R[X] := -(∑ q ∈ Q, monomial (2 * q) (algebraMap ℂ R (B' q)))
  let U (z : ℂ) := torusPotentialPolynomial X Q (fun q ↦ algebraMap ℂ R (B q z))
  have hD : CoefficientDerivative U D m := by
    intro d
    simp only [U, D, torusPotentialPolynomial, coeff_sub, coeff_neg, finset_sum_coeff]
    rw [← zero_sub (∑ q ∈ Q, (monomial (2 * q) (algebraMap ℂ R (B' q))).coeff d)]
    refine (hasDerivAt_const m _).sub (HasDerivAt.sum fun q hq ↦ ?_)
    by_cases h : 2 * q = d
    · simpa only [coeff_monomial, if_pos h, Algebra.algebraMap_eq_smul_one] using (hB q hq).smul_const (1 : R)
    · simp only [coeff_monomial, if_neg h]
      exact hasDerivAt_const m 0
  have he (z : ℂ) : F z = C (torusFreeMassResolvent z) * neumann (N + 1) (U z * C (torusFreeMassResolvent z)) :=
    torusParametrixPolynomial_eq_neumann _ _ _
  have hg := torusFreeMassResolvent_hasDerivAt (L := L) hm
  have h := finiteParametrix_coefficient_hasDerivAt_mass (by omega : j < N + 1) (torusFreeMassResolvent (L := L))
    (by simpa only [torusFreeMassResolvent, dif_pos hm] using hg) U D
    (fun z ↦ torusPotentialPolynomial_vanishesBelow X Q _ hQ) hD
  dsimp only at h
  simp_rw [← he] at h
  have hZ : D - 1 = -(Z.map (algebraMap ℂ R)) := by
    simp only [D, Z, torusMassWardFactor, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum,
      Polynomial.map_monomial]
    abel
  have hComm := scalarPolynomial_commutes Z (F m)
  rw [hZ, mul_neg, neg_mul, coeff_neg, ← hComm.eq, mul_assoc, ← pow_two] at h
  exact h

/-- Translating the potential by a constant touches exactly one coupling
slot. The derivative in that slot is the numerical parametrix square. -/
theorem torusParametrix_coeff_hasDerivAt_constantInsertion (N j : ℕ) (hj : j + 1 ≤ N)
    (X G : PhysicalTorusOperator L) (Q : Finset ℕ) (B : ℕ → PhysicalTorusOperator L)
    (hQ : ∀ q ∈ Q, 0 < q) (c : ℂ) :
    let F (z : ℂ) := torusParametrixPolynomial N G (torusPotentialPolynomial (X + (z * c) • 1) Q B)
    HasDerivAt (fun z ↦ (F z).coeff (j + 1)) (c • ((F 0) ^ 2).coeff j) 0 := by
  intro F
  let R := PhysicalTorusOperator L
  let U := torusPotentialPolynomial X Q B
  have hU (z : ℂ) : torusPotentialPolynomial (X + (z * c) • 1) Q B =
      U + monomial 1 (z • (c • (1 : R))) := by
    simp only [U, torusPotentialPolynomial, map_add, smul_smul]
    abel
  have he (z : ℂ) : F z = C G * neumann (N + 1) ((U + monomial 1 (z • (c • (1 : R)))) * C G) := by
    change torusParametrixPolynomial N G _ = _
    rw [torusParametrixPolynomial_eq_neumann, hU]
  have h := finiteParametrix_coefficient_hasDerivAt_linearInsertion (s := (0 : ℂ))
    (by omega : j + 1 < N + 1) G U (torusPotentialPolynomial_vanishesBelow X Q B hQ) (c • (1 : R))
  have hC : monomial 1 (c • (1 : R)) = (monomial 1 c).map (algebraMap ℂ R) := by
    rw [Polynomial.map_monomial, Algebra.algebraMap_eq_smul_one]
  have hc := scalarPolynomial_commutes (monomial 1 c) (F 0)
  have hMark : (F 0 * monomial 1 (c • (1 : R)) * F 0).coeff (j + 1) = c • ((F 0) ^ 2).coeff j := by
    rw [hC, ← hc.eq, mul_assoc, ← pow_two, ← hC, coeff_monomial_mul, Algebra.smul_mul_assoc, one_mul]
  rw [← hMark]
  simpa only [he] using h

end PAM4D
