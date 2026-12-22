import PAM4D.Ward

/-!
# Evaluation of the exact even Ward coefficients
-/

open Finset Polynomial
open scoped BigOperators Polynomial

noncomputable section
namespace PAM4D

/-- Positive even derivative coefficients, indexed from zero for the
finite high-degree Ward defect estimate. -/
def evenWardPolynomial (N : ℕ) (z : ℕ → ℂ) : ℂ[X] :=
  1 + ∑ p ∈ range N, monomial (2 * (p + 1)) (z p)

theorem evenWardPolynomial_mul_coeff (N n : ℕ) (z : ℕ → ℂ) (D : ℂ[X]) :
    (evenWardPolynomial N z * D).coeff (2 * n) = D.coeff (2 * n) +
      ∑ p ∈ (range N).filter (fun p ↦ p + 1 ≤ n), z p * D.coeff (2 * (n - (p + 1))) := by
  rw [evenWardPolynomial, add_mul, one_mul, sum_mul, coeff_add, finset_sum_coeff, Finset.sum_filter]
  apply congrArg (D.coeff (2 * n) + ·)
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p + 1 ≤ n
  · rw [if_pos hp]
    have h := coeff_monomial_mul D (2 * (p + 1)) (2 * (n - (p + 1))) (z p)
    rwa [show 2 * (n - (p + 1)) + 2 * (p + 1) = 2 * n by omega] at h
  · rw [if_neg hp, coeff_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have h := Finset.mem_antidiagonal.mp hj
    rw [coeff_monomial_of_ne _ (by omega), zero_mul]

theorem evenWardPolynomial_positive_eq (N : ℕ) (z : ℕ → ℂ) (D : ℂ[X])
    (hD₀ : D.coeff 0 = 1) (q : ℕ) (hq : q < N)
    (hWard : (evenWardPolynomial N z * D).coeff (2 * (q + 1)) = 0) :
    let d (q : ℕ) := D.coeff (2 * (q + 1))
    d q + z q + ∑ p ∈ (range N).filter (fun p ↦ p < q), z p * d (q - (p + 1)) = 0 := by
  intro d
  classical
  rw [evenWardPolynomial_mul_coeff] at hWard
  have h := hWard
  have hSet : (range N).filter (fun p ↦ p + 1 ≤ q + 1) = insert q ((range N).filter (fun p ↦ p < q)) := by
    ext p
    simp only [mem_filter, mem_range, mem_insert]
    omega
  rw [hSet, sum_insert (by simp), Nat.sub_self, mul_zero, hD₀, mul_one] at h
  convert h using 1
  rw [← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hpq := (mem_filter.mp hp).2
  change z p * D.coeff (2 * (q - (p + 1) + 1)) = _
  rw [show q - (p + 1) + 1 = q + 1 - (p + 1) by omega]

set_option maxHeartbeats 600000 in
/-- The retained microscopic Ward coefficient identities imply the exact
numerical cancellation required by the geometric-tail bound. -/
theorem evenWardPolynomial_numeric_cancellation (N : ℕ) (z : ℕ → ℂ) (D : ℂ[X])
    (hD₀ : D.coeff 0 = 1)
    (hWard : ∀ n : ℕ, 0 < n → n ≤ N → (evenWardPolynomial N z * D).coeff (2 * n) = 0) :
    let d (q : ℕ) := D.coeff (2 * (q + 1))
    (∑ p ∈ range N, z p) + (∑ q ∈ range N, d q) +
      (∑ j ∈ ((range N) ×ˢ (range N)).filter (fun j => ¬N < j.1 + j.2 + 2), z j.1 * d j.2) = 0 := by
  intro d
  classical
  have hEq (q : ℕ) (hq : q ∈ range N) : d q + z q +
      ∑ p ∈ (range N).filter (fun p ↦ p < q), z p * d (q - (p + 1)) = 0 := by
    exact evenWardPolynomial_positive_eq N z D hD₀ q (mem_range.mp hq)
      (hWard (q + 1) (by omega) (by have := mem_range.mp hq; omega))
  have hTotal : (∑ q ∈ range N, (d q + z q +
      ∑ p ∈ (range N).filter (fun p ↦ p < q), z p * d (q - (p + 1)))) = 0 :=
    Finset.sum_eq_zero hEq
  have hPair :
      (∑ j ∈ ((range N) ×ˢ (range N)).filter (fun j => ¬N < j.1 + j.2 + 2), z j.1 * d j.2) =
        ∑ q ∈ range N, ∑ p ∈ (range N).filter (fun p ↦ p < q), z p * d (q - (p + 1)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1 + j.2 + 1, j.1⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_product, mem_range, not_lt] at hj
      simp only [mem_sigma, mem_filter, mem_range]
      omega
    · intro a ha b hb h
      have h₁ := congrArg Sigma.fst h
      have h₂ := congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.2) h
      apply Prod.ext <;> dsimp only at h₁ h₂ ⊢ <;> omega
    · intro a ha
      have ha' := Finset.mem_sigma.mp ha
      have haN := mem_range.mp ha'.1
      have hap := mem_filter.mp ha'.2
      refine ⟨(a.2, a.1 - (a.2 + 1)), ?_, ?_⟩
      · simp only [mem_filter, mem_product, mem_range, not_lt] at *
        omega
      · rcases a with ⟨a, p⟩
        simp only at haN hap
        change (⟨p + (a - (p + 1)) + 1, p⟩ : Σ _ : ℕ, ℕ) = ⟨a, p⟩
        rw [show p + (a - (p + 1)) + 1 = a by omega]
    · intro j hj
      change z j.1 * d j.2 = z j.1 * d (j.1 + j.2 + 1 - (j.1 + 1))
      rw [show j.1 + j.2 + 1 - (j.1 + 1) = j.2 by omega]
  rw [hPair]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_comm (∑ q ∈ range N, d q)] at hTotal
  exact hTotal

set_option maxHeartbeats 550000 in
/-- A geometric bound on the physical susceptibility coefficients gives
the sharp coefficientwise bound on the scalar mass derivatives. -/
theorem evenWardPolynomial_coefficient_bound (N : ℕ) (z : ℕ → ℂ) (D : ℂ[X])
    (hD₀ : D.coeff 0 = 1)
    (hWard : ∀ n : ℕ, 0 < n → n ≤ N → (evenWardPolynomial N z * D).coeff (2 * n) = 0)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hD : ∀ q < N, ‖D.coeff (2 * (q + 1))‖ ≤ C * r ^ (q + 1)) :
    ∀ q < N, ‖z q‖ ≤ C * r ^ (q + 1) * (1 + C) ^ q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    let d (p : ℕ) := D.coeff (2 * (p + 1))
    have h := evenWardPolynomial_positive_eq N z D hD₀ q hq (hWard _ (by omega) (by omega))
    have hset : (range N).filter (fun p ↦ p < q) = range q := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    change d q + z q + (∑ p ∈ (range N).filter (fun p ↦ p < q), z p * d (q - (p + 1))) = 0 at h
    rw [hset] at h
    have hz : z q = -(d q + ∑ p ∈ range q, z p * d (q - (p + 1))) := by
      linear_combination h
    have hSum : (∑ p ∈ range q, ‖z p * d (q - (p + 1))‖) ≤
        (C * r ^ (q + 1) * C) * ∑ p ∈ range q, (1 + C) ^ p := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hpq := mem_range.mp hp
      rw [norm_mul]
      refine (mul_le_mul (ih p hpq (hpq.trans hq)) (hD _ (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show q - (p + 1) + 1 = q - p by omega]
      calc
        _ = (C * (r ^ (p + 1) * r ^ (q - p)) * C) * (1 + C) ^ p := by ring
        _ = _ := by rw [← pow_add, show p + 1 + (q - p) = q + 1 by omega]
    rw [hz, norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add (hD q hq) ((norm_sum_le _ _).trans hSum)).trans_eq ?_)
    have hGeom := geom_sum_mul (1 + C) q
    rw [add_sub_cancel_left] at hGeom
    calc
      _ = C * r ^ (q + 1) * (1 + (∑ p ∈ range q, (1 + C) ^ p) * C) := by ring
      _ = _ := by rw [hGeom, add_sub_cancel]

end PAM4D
