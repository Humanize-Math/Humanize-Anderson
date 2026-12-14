import PAM4D.RG
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Algebra.Basic

/-!
# Homogeneity along the coupling homotopy

Rescaling the formal coupling multiplies a retained coefficient by its
own homogeneous power. The triangular terminal mass normalization
commutes with this rescaling for noncommuting operator coefficients.
-/

open Polynomial
open scoped Polynomial

noncomputable section

namespace PAM4D

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Substitute `v X` for the formal coupling in the operator polynomial. -/
def rescaleCoupling (v : ℝ) : R[X] →+* R[X] :=
  eval₂RingHom' C (monomial 1 (algebraMap ℝ R v)) (by
    intro r
    unfold Commute SemiconjBy
    rw [C_mul_monomial, monomial_mul_C, Algebra.commutes v r])

@[simp] theorem rescaleCoupling_monomial (v : ℝ) (n : ℕ) (r : R) :
    rescaleCoupling v (monomial n r) = monomial n (v ^ n • r) := by
  rw [rescaleCoupling, eval₂RingHom'_apply, eval₂_monomial, monomial_pow, C_mul_monomial,
    one_mul, ← map_pow, Algebra.smul_def, Algebra.commutes (v ^ n) r]

@[simp] theorem rescaleCoupling_C (v : ℝ) (r : R) : rescaleCoupling v (C r) = C r := by
  rw [← monomial_zero_left, rescaleCoupling_monomial, pow_zero, one_smul]

theorem rescaleCoupling_coeff (v : ℝ) (P : R[X]) (n : ℕ) :
    (rescaleCoupling v P).coeff n = v ^ n • P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, smul_add]
  | monomial d a =>
    by_cases h : d = n
    · subst d; simp
    · simp [coeff_monomial, h, Ne.symm h]

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- The unique coefficientwise mass normalization commutes with the
homotopy used in the three-channel bootstrap. -/
theorem normalizedPotential_rescaleCoupling (M : R →ₗ[ℝ] A) (J : A →ₗ[ℝ] R)
    (N : ℕ) (G : R) (W : R[X]) (v : ℝ) (q : ℕ) :
    normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) (rescaleCoupling v W) q =
      rescaleCoupling v (normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) W q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [normalizedPotential, ih, map_sub, rescaleCoupling_monomial]
    rw [← rescaleCoupling_C (R := R) v G]
    rw [← map_finiteVertex, rescaleCoupling_coeff]
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.map_smul, rescaleCoupling_C]

/-- At any retained degree the normalized operator coefficient has exactly
the corresponding power of the homotopy parameter. -/
theorem normalizedPotential_rescaleCoupling_coeff (M : R →ₗ[ℝ] A) (J : A →ₗ[ℝ] R)
    (N : ℕ) (G : R) (W : R[X]) (v : ℝ) (q d : ℕ) :
    (normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) (rescaleCoupling v W) q).coeff d =
      v ^ d • (normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) W q).coeff d := by
  rw [normalizedPotential_rescaleCoupling, rescaleCoupling_coeff]

end PAM4D
