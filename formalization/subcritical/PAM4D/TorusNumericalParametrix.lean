import PAM4D.TorusFreeResolvent
import PAM4D.ParametrixResidualExpectation
import PAM4D.NoiseMultiplication

/-!
# Exact numerical residual on the physical torus operator domain

The operator polynomial is first multiplied on the right by the free
Green operator. Evaluation at the real numerical coupling then gives
the parametrix into the unbounded generator's common domain.
-/

open Finset MeasureTheory Polynomial
open scoped BigOperators Polynomial

noncomputable section
namespace PAM4D

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Evaluate at a real scalar in a possibly noncommutative operator ring. -/
def evalRealOperatorPolynomial (v : ℝ) : R[X] →+* R :=
  eval₂RingHom' (RingHom.id _) (algebraMap ℝ R v) (fun r ↦ (Algebra.commutes v r).symm)

@[simp] theorem evalRealOperatorPolynomial_monomial (v : ℝ) (j : ℕ) (r : R) :
    evalRealOperatorPolynomial v (monomial j r) = v ^ j • r := by
  rw [evalRealOperatorPolynomial, eval₂RingHom'_apply, eval₂_monomial, RingHom.id_apply,
    ← map_pow, Algebra.smul_def, Algebra.commutes]

@[simp] theorem evalRealOperatorPolynomial_C (v : ℝ) (r : R) :
    evalRealOperatorPolynomial v (C r) = r := by
  rw [← monomial_zero_left, evalRealOperatorPolynomial_monomial, pow_zero, one_smul]

variable {L : ℝ} [Fact (0 < L)]

/-- The finite noise and bare counterterm polynomial, with the sign used
on the right of the free-generator difference. -/
def torusPotentialPolynomial (X : PhysicalTorusOperator L) (Q : Finset ℕ)
    (B : ℕ → PhysicalTorusOperator L) : (PhysicalTorusOperator L)[X] :=
  monomial 1 X - ∑ q ∈ Q, monomial (2 * q) (B q)

/-- The actual parametrix before retaining its first `N + 1` coefficients. -/
def torusParametrixPolynomial (N : ℕ) (G : PhysicalTorusOperator L) (U : (PhysicalTorusOperator L)[X]) :
    (PhysicalTorusOperator L)[X] := C G * (1 + finiteVertex N (U * C G) (1 : (PhysicalTorusOperator L)[X]))

theorem torusParametrixPolynomial_eq (N : ℕ) (G : PhysicalTorusOperator L) (U : (PhysicalTorusOperator L)[X]) :
    torusParametrixPolynomial N G U = C G + C G * finiteVertex N U (C G) * C G := by
  simp only [torusParametrixPolynomial, mul_add, mul_one, finiteVertex]
  noncomm_ring

private theorem torusPotentialPolynomial_mul_C (X : PhysicalTorusOperator L) (Q : Finset ℕ)
    (B : ℕ → PhysicalTorusOperator L) (G : PhysicalTorusOperator L) :
    torusPotentialPolynomial X Q B * C G = torusPotentialPolynomial (X * G) Q (fun q ↦ B q * G) := by
  simp [torusPotentialPolynomial, sub_mul, sum_mul, monomial_mul_C]

private theorem residualBarePairs_sum_unordered {A : Type*} [AddCommMonoid A] (N : ℕ) (Q : Finset ℕ)
    (f : ℕ → ℕ → A) :
    (∑ p ∈ residualBarePairs N Q, f p.1 p.2) =
      ∑ q ∈ Q, ∑ j ∈ (range (N + 1)).filter (fun j ↦ N < 2 * q + j), f q j := by
  rw [residualBarePairs, sum_filter, sum_product]
  simp_rw [sum_filter]

/-- The finite residual identity for a Green operator on the common
physical domain, including masses outside the right half-plane. -/
theorem torusNumericalParametrix_left_residual_withGreen (N : ℕ) (X : PhysicalTorusOperator L) (Q : Finset ℕ)
    (B : ℕ → PhysicalTorusOperator L) (hQ : ∀ q ∈ Q, 0 < q) (v : ℝ) (m : ℂ)
    (G : PhysicalTorusOperator L) (Gdomain : PhysicalTorusL2 L →ₗ[ℂ] torusFreeDomain L)
    (hcoe : ∀ f, (Gdomain f : PhysicalTorusL2 L) = G f)
    (hinv : ∀ f, torusFreeGenerator L (Gdomain f) + (m - 1) • G f = f) :
    let U := torusPotentialPolynomial X Q B
    let H := 1 + finiteVertex N (U * C G) (1 : (PhysicalTorusOperator L)[X])
    let F := torusParametrixPolynomial N G U
    let R := evalRealOperatorPolynomial v (retainedPolynomial N H)
    let P := Gdomain.comp R.toLinearMap
    let V := evalRealOperatorPolynomial v U
    ∀ f : PhysicalTorusL2 L,
      torusFreeGenerator L (P f) + (m - 1) • (P f : PhysicalTorusL2 L) - V (P f) =
        f + (-(v ^ (1 + N) • (X * F.coeff N)) +
          ∑ p ∈ residualBarePairs N Q, v ^ (2 * p.1 + p.2) • (B p.1 * F.coeff p.2)) f := by
  intro U H F R P V f
  let U' := torusPotentialPolynomial (X * G) Q (fun q ↦ B q * G)
  let H' := 1 + finiteVertex N U' 1
  have h := retainedParametrix_left_residual_noise_and_bare N
    (show (1 : PhysicalTorusOperator L) * 1 = 1 by rw [one_mul])
    (X * G) Q (fun q ↦ B q * G) hQ
  dsimp only at h
  simp only [C_1, mul_one, one_mul] at h
  change (1 - U') * retainedPolynomial N H' = 1 - monomial (1 + N) (X * G * H'.coeff N) +
    ∑ q ∈ Q, ∑ j ∈ (range (N + 1)).filter (fun j ↦ N < 2 * q + j),
      monomial (2 * q + j) (B q * G * H'.coeff j) at h
  have hU' : U' = U * C G := (torusPotentialPolynomial_mul_C X Q B G).symm
  have hH' : H' = H := by dsimp only [H', H]; rw [hU']
  rw [hH', hU'] at h
  have hCoef (j : ℕ) : F.coeff j = G * H.coeff j := coeff_C_mul (a := G) (n := j) H
  have hEval := congrArg (evalRealOperatorPolynomial (R := PhysicalTorusOperator L) v) h
  have hR : (1 - V * G) * R = 1 - v ^ (1 + N) • (X * F.coeff N) +
      ∑ q ∈ Q, ∑ j ∈ (range (N + 1)).filter (fun j ↦ N < 2 * q + j),
        v ^ (2 * q + j) • (B q * F.coeff j) := by
    simpa only [R, V, map_mul, map_one, map_add, map_sub, map_sum, evalRealOperatorPolynomial_C,
      evalRealOperatorPolynomial_monomial, ← mul_assoc, hCoef] using hEval
  have hPoint := congrArg (fun A : PhysicalTorusOperator L ↦ A f) hR
  simp only [sub_mul, one_mul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at hPoint
  change torusFreeGenerator L (Gdomain (R f)) + (m - 1) • (Gdomain (R f) : PhysicalTorusL2 L)
    - V (Gdomain (R f)) = _
  rw [hcoe, hinv, residualBarePairs_sum_unordered N Q
    (fun q j ↦ v ^ (2 * q + j) • (B q * F.coeff j))]
  simpa only [sub_eq_add_neg, add_assoc, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply] using hPoint

/-- The numerical identity on the common physical domain for a positive
real part of the mass. -/
theorem torusNumericalParametrix_left_residual (N : ℕ) (X : PhysicalTorusOperator L) (Q : Finset ℕ)
    (B : ℕ → PhysicalTorusOperator L) (hQ : ∀ q ∈ Q, 0 < q) (v : ℝ) (m : ℂ) (hm : 0 < m.re) :
    let G := torusFreeResolvent m hm
    let U := torusPotentialPolynomial X Q B
    let H := 1 + finiteVertex N (U * C G) (1 : (PhysicalTorusOperator L)[X])
    let F := torusParametrixPolynomial N G U
    let R := evalRealOperatorPolynomial v (retainedPolynomial N H)
    let P := (torusFreeResolventDomain m hm).comp R.toLinearMap
    let V := evalRealOperatorPolynomial v U
    ∀ f : PhysicalTorusL2 L,
      torusFreeGenerator L (P f) + (m - 1) • (P f : PhysicalTorusL2 L) - V (P f) =
        f + (-(v ^ (1 + N) • (X * F.coeff N)) +
          ∑ p ∈ residualBarePairs N Q, v ^ (2 * p.1 + p.2) • (B p.1 * F.coeff p.2)) f :=
  torusNumericalParametrix_left_residual_withGreen N X Q B hQ v m (torusFreeResolvent m hm)
    (torusFreeResolventDomain m hm) (torusFreeResolventDomain_coe m hm)
    (torusFreeGenerator_resolvent m hm)

/-- Numerical parametrix mapping into the common free domain. -/
def torusNumericalParametrixDomain (N : ℕ) (m : ℂ) (hm : 0 < m.re) (v : ℝ)
    (U : (PhysicalTorusOperator L)[X]) : PhysicalTorusL2 L →ₗ[ℂ] torusFreeDomain L :=
  let G := torusFreeResolvent m hm
  let H := 1 + finiteVertex N (U * C G) 1
  (torusFreeResolventDomain m hm).comp (evalRealOperatorPolynomial v (retainedPolynomial N H)).toLinearMap

/-- The same numerical parametrix viewed as a bounded ambient operator. -/
def torusNumericalParametrix (N : ℕ) (m : ℂ) (hm : 0 < m.re) (v : ℝ)
    (U : (PhysicalTorusOperator L)[X]) : PhysicalTorusOperator L :=
  let G := torusFreeResolvent m hm
  let H := 1 + finiteVertex N (U * C G) 1
  G.comp (evalRealOperatorPolynomial v (retainedPolynomial N H))

@[simp] theorem torusNumericalParametrixDomain_coe (N : ℕ) (m : ℂ) (hm : 0 < m.re) (v : ℝ)
    (U : (PhysicalTorusOperator L)[X]) (f : PhysicalTorusL2 L) :
    (torusNumericalParametrixDomain N m hm v U f : PhysicalTorusL2 L) = torusNumericalParametrix N m hm v U f := rfl

/-- The last-noise and over-cutoff bare products form the exact residual. -/
def torusNumericalResidual (N : ℕ) (m : ℂ) (hm : 0 < m.re) (v : ℝ)
    (X : PhysicalTorusOperator L) (Q : Finset ℕ) (B : ℕ → PhysicalTorusOperator L) : PhysicalTorusOperator L :=
  let F := torusParametrixPolynomial N (torusFreeResolvent m hm) (torusPotentialPolynomial X Q B);
  -(v ^ (1 + N) • (X * F.coeff N)) +
    ∑ p ∈ residualBarePairs N Q, v ^ (2 * p.1 + p.2) • (B p.1 * F.coeff p.2)

theorem torusNumericalParametrix_domain_residual (N : ℕ) (m : ℂ) (hm : 0 < m.re) (v : ℝ)
    (X : PhysicalTorusOperator L) (Q : Finset ℕ) (B : ℕ → PhysicalTorusOperator L)
    (hQ : ∀ q ∈ Q, 0 < q) (f : PhysicalTorusL2 L) :
    let U := torusPotentialPolynomial X Q B
    let p := torusNumericalParametrixDomain N m hm v U f
    torusFreeGenerator L p + (m - 1) • (p : PhysicalTorusL2 L) - evalRealOperatorPolynomial v U p =
      f + torusNumericalResidual N m hm v X Q B f :=
  torusNumericalParametrix_left_residual N X Q B hQ v m hm f

end PAM4D
