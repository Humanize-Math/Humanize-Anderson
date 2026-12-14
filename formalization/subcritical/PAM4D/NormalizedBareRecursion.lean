import PAM4D.NormalizedBareCoefficients

/-!
# Triangular recursion for each physical counterterm coefficient
-/

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators ContinuousMap Polynomial

noncomputable section
namespace PAM4D

section Algebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

theorem normalizedBarePolynomial_coeff_zero (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R)
    (hMJ : ∀ c, M (J c) = c) (G : R) (W : R[X]) (hW : VanishesBelow 1 W) (N : ℕ) :
    (normalizedBarePolynomial M J N G W).coeff 0 = 0 := by
  have hV := (normalizedPotential_normalization M.toAddMonoidHom J.toAddMonoidHom hMJ N (C G) W hW N).1 0
    (by decide : 0 < 1)
  rw [normalizedBarePolynomial_coeff M J N G W (Nat.zero_le _), coeff_sub, hV,
    hW 0 (by decide : 0 < 1), sub_zero, map_zero]

/-- A completed step is independent of every later geometric cutoff. -/
theorem normalizedPotential_steps_cutoff (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R)
    (hMJ : ∀ c, M (J c) = c) (K W : R[X]) (hW : VanishesBelow 1 W) {N N' q : ℕ}
    (hN : N ≤ N') (hq : q ≤ N) :
    normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N K W q =
      normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N' K W q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    let U := normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N K W q
    have hU : VanishesBelow 1 U := (normalizedPotential_normalization M.toAddMonoidHom J.toAddMonoidHom hMJ N K W hW q).1
    rw [normalizedPotential, normalizedPotential, ← ih (by omega)]
    change U - monomial (q + 1) (J (M ((finiteVertex (N + 1) U K).coeff (q + 1)))) =
      U - monomial (q + 1) (J (M ((finiteVertex (N' + 1) U K).coeff (q + 1))))
    rw [coeff_finiteVertex_cutoff hU hq hN]

private theorem normalizedPotential_coeff_beyond_step (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R)
    (N : ℕ) (K W : R[X]) {q d : ℕ} (h : q < d) :
    (normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N K W q).coeff d = W.coeff d := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [normalizedPotential, coeff_sub, coeff_monomial_of_ne _ (Nat.ne_of_lt h), sub_zero]
    exact ih (by omega)

/-- The next bare scalar coefficient is the expected vertex coefficient
computed using precisely the earlier normalization steps. -/
theorem normalizedBarePolynomial_succ_coeff (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R)
    (hMJ : ∀ c, M (J c) = c) (G : R) (W : R[X]) (hW : VanishesBelow 1 W) {N d : ℕ}
    (hd : d + 1 ≤ N) :
    (normalizedBarePolynomial M J N G W).coeff (d + 1) =
      M ((finiteVertex (d + 2)
        (normalizedPotential M.toAddMonoidHom J.toAddMonoidHom d (C G) W d) (C G)).coeff (d + 1)) := by
  let U := normalizedPotential M.toAddMonoidHom J.toAddMonoidHom (d + 1) (C G) W d
  rw [normalizedBarePolynomial_coeff M J N G W hd, coeff_sub,
    ← normalizedPotential_cutoff M.toAddMonoidHom J.toAddMonoidHom hMJ (K := C G) (W := W) hW hd (d + 1) le_rfl,
    normalizedPotential]
  change M (W.coeff (d + 1) - (U - monomial (d + 1) (J
      (M ((finiteVertex (d + 2) U (C G)).coeff (d + 1))))).coeff (d + 1)) = _
  rw [coeff_sub, coeff_monomial, if_pos rfl,
    normalizedPotential_coeff_beyond_step M J (d + 1) (C G) W (Nat.lt_succ_self d), sub_sub_cancel, hMJ]
  rw [normalizedPotential_steps_cutoff M J hMJ (C G) W hW (Nat.le_succ d) le_rfl]

/-- Changing the auxiliary working cutoff preserves every physical
counterterm coefficient already retained at the smaller cutoff. -/
theorem normalizedBarePolynomial_coeff_cutoff (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R)
    (hMJ : ∀ c, M (J c) = c) (G : R) (W : R[X]) (hW : VanishesBelow 1 W) {N N' d : ℕ}
    (hd : d ≤ N) (hN : N ≤ N') :
    (normalizedBarePolynomial M J N G W).coeff d = (normalizedBarePolynomial M J N' G W).coeff d := by
  cases d with
  | zero => rw [normalizedBarePolynomial_coeff_zero M J hMJ G W hW N,
      normalizedBarePolynomial_coeff_zero M J hMJ G W hW N']
  | succ d => rw [normalizedBarePolynomial_succ_coeff M J hMJ G W hW hd,
      normalizedBarePolynomial_succ_coeff M J hMJ G W hW (hd.trans hN)]

end Algebra

end PAM4D
