import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace PAM4D

open MeasureTheory
open scoped Polynomial

section FiniteInverse

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Differentiating a two-sided inverse in a (possibly noncommutative) finite
operator algebra. `hproduct` is the Leibniz rule applied to the inverse identity. -/
theorem inverseDerivative {a p da dp : A} (hleft : p * a = 1)
    (hproduct : da * p + a * dp = 0) : dp = -(p * da * p) := by
  have h := congrArg (p * ·) hproduct
  change p * (da * p + a * dp) = p * 0 at h
  rw [mul_add, mul_zero, ← mul_assoc p a dp, hleft, one_mul, ← mul_assoc] at h
  exact eq_neg_of_add_eq_zero_right h

/-- A central scalar derivative leaves the square of the formal inverse. -/
theorem inverseDerivative_scalar {a p dp : A} {z : R} (hleft : p * a = 1)
    (hproduct : algebraMap R A z * p + a * dp = 0) : dp = (-z) • (p * p) := by
  rw [inverseDerivative hleft hproduct, ← Algebra.commutes z p,
    mul_assoc, ← Algebra.smul_def, neg_smul]

/-- After applying the expected normalized zero mode, its derivative is `-m⁻²`.
The resulting Ward identity is an identity in the truncated scalar algebra `R`. -/
theorem finiteWardIdentity (zeroMode : A →ₗ[R] R) {a p dp : A} {z μ : R}
    (hleft : p * a = 1) (hproduct : algebraMap R A z * p + a * dp = 0)
    (hnormalizedDerivative : zeroMode dp = -μ) {mSquared : R}
    (hmass : mSquared * μ = 1) : z * (mSquared * zeroMode (p * p)) = 1 := by
  rw [inverseDerivative_scalar hleft hproduct, map_smul, smul_eq_mul, neg_mul,
    neg_inj] at hnormalizedDerivative
  rw [mul_left_comm, hnormalizedDerivative, hmass]

end FiniteInverse

/-! The constant mode is a real standard Gaussian. Its integration by parts
can be proved directly for every polynomial in that coordinate. -/

/-- Density of the standard real Gaussian used in the constant noise mode. -/
noncomputable def standardGaussianDensity (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)

private theorem hasDerivAt_standardGaussianDensity (x : ℝ) :
    HasDerivAt standardGaussianDensity (-(x * standardGaussianDensity x)) x := by
  have h := ((((hasDerivAt_id x).pow 2).const_mul (-(1 / 2 : ℝ))).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  unfold standardGaussianDensity
  simp only [Nat.cast_ofNat, Nat.reduceSub, id_eq, pow_one, mul_one]
  ring

theorem integrable_polynomial_standardGaussian (p : ℝ[X]) :
    Integrable fun x => p.eval x * standardGaussianDensity x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, add_mul] using hp.add hq
  | monomial n a =>
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (s := (n : ℝ))
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h := h.const_mul (a * (Real.sqrt (2 * Real.pi))⁻¹)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Polynomial.eval_monomial, Real.rpow_natCast]
    unfold standardGaussianDensity
    ring

/-- Gaussian integration by parts for the constant-mode polynomial in `wd:constant`.
The three integrability conditions are proved for polynomials of every degree. -/
theorem gaussianPolynomial_integrationByParts (p : ℝ[X]) :
    (∫ x, x * p.eval x * standardGaussianDensity x) =
      ∫ x, p.derivative.eval x * standardGaussianDensity x := by
  have hx := integrable_polynomial_standardGaussian (Polynomial.X * p)
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hx
  have hneg : Integrable ((fun x => p.eval x) * fun x => -(x * standardGaussianDensity x)) := by
    refine hx.neg.congr (Filter.Eventually.of_forall fun x => ?_)
    change -(x * p.eval x * standardGaussianDensity x) = p.eval x * -(x * standardGaussianDensity x)
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    p.hasDerivAt hasDerivAt_standardGaussianDensity hneg
    (integrable_polynomial_standardGaussian p.derivative) (integrable_polynomial_standardGaussian p)
  have heq : (fun x => p.eval x * -(x * standardGaussianDensity x)) =
      fun x => -(x * p.eval x * standardGaussianDensity x) := by
    funext x
    ring
  rw [heq, integral_neg, neg_inj] at h
  exact h

/-- The volume and mass factors in the constant-noise cut (the paper's `L²`
is `rootVolume`). Gaussian integration by parts is used only in `hGaussian`. -/
theorem constantModeIdentity {K : Type*} [Field K]
    {g m rootVolume correlation gammaMoment derivativeMoment squareMoment : K}
    (hm : m ≠ 0) (hvolume : rootVolume ≠ 0)
    (hlinear : correlation = g * m⁻¹ ^ 2 * rootVolume * gammaMoment)
    (hGaussian : gammaMoment = derivativeMoment)
    (hderivative : derivativeMoment = g * rootVolume⁻¹ * squareMoment) :
    g ^ 2 * (m ^ 2 / rootVolume ^ 2 * squareMoment) =
      m ^ 4 / rootVolume ^ 2 * correlation := by
  rw [hlinear, hGaussian, hderivative]
  field_simp
  ring

/-- Cancellation of the period, mass, and weak-coupling factors in the
constant-mode Cauchy–Schwarz bound. -/
theorem susceptibility_coefficient_bound {C scale b corr D : ℝ} {q : ℕ}
    (hscale : 0 < scale) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hCS : |corr| ≤ (C * scale * b ^ (4 * q)).sqrt * (C * scale).sqrt)
    (hD : D = corr / scale) : |D| ≤ C * b ^ (2 * q) := by
  have hpow : b ^ (4 * q) = (b ^ (2 * q)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow, Real.sqrt_mul (mul_nonneg hC hscale.le), Real.sqrt_sq (pow_nonneg hb _),
    mul_assoc, mul_comm (b ^ (2 * q)), ← mul_assoc,
    Real.mul_self_sqrt (mul_nonneg hC hscale.le)] at hCS
  rw [hD, abs_div, abs_of_pos hscale, div_le_iff₀ hscale]
  linarith only [hCS, show C * scale * b ^ (2 * q) = C * b ^ (2 * q) * scale by ring]

/-- The numerical Ward identity and its stability bound after evaluating the
finite series. This does not require the numerical product to be exactly one. -/
theorem numericalWard_bound {Z D β R : ℂ} (hβ : β ≠ 0) (hproduct : Z * D = 1 + R) :
    ‖Z - β‖ ≤ ‖β‖ * (‖R‖ + ‖Z‖ * ‖D - β⁻¹‖) := by
  have heq : Z - β = β * (R - Z * (D - β⁻¹)) := by
    have hβinv : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
    calc
      Z - β = β * (R - (1 + R)) + Z * (β * β⁻¹) := by rw [hβinv]; ring
      _ = β * (R - Z * (D - β⁻¹)) := by rw [← hproduct]; ring
  rw [heq, norm_mul]
  gcongr
  exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])

/-- High half-degrees in the numerical product of the degree-`N` Ward series.
Index `p` represents half-degree `p + 1`. -/
def wardHighPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range N) ×ˢ (Finset.range N)).filter (fun j => N < j.1 + j.2 + 2)

/-- The high-degree defect has a uniform geometric tail. For each fixed
first degree, the exponents in its row start at `N + 1` and never repeat. -/
theorem wardHighPairs_bound (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    (∑ pq ∈ wardHighPairs N, r ^ (pq.1 + pq.2 + 2)) ≤
      (N : ℝ) * (r ^ (N + 1) / (1 - r)) := by
  classical
  have hrow (p : ℕ) :
      (∑ q ∈ (Finset.range N).filter (fun q => N < p + q + 2), r ^ (p + q + 2)) ≤
        r ^ (N + 1) / (1 - r) := by
    let rows := (Finset.range N).filter (fun q => N < p + q + 2)
    let exponent := fun q : ℕ => p + q + 1 - N
    have hexponent (q : ℕ) (hq : q ∈ rows) : p + q + 2 = (N + 1) + exponent q := by
      have h := (Finset.mem_filter.mp hq).2
      unfold exponent
      omega
    have hinj : Set.InjOn exponent rows := by
      intro a ha b hb hab
      have h₁ := hexponent a ha
      have h₂ := hexponent b hb
      omega
    change (∑ q ∈ rows, r ^ (p + q + 2)) ≤ _
    calc
      _ = r ^ (N + 1) * ∑ j ∈ rows.image exponent, r ^ j := by
        rw [Finset.mul_sum, Finset.sum_image hinj]
        apply Finset.sum_congr rfl
        intro q hq
        rw [hexponent q hq, pow_add]
      _ ≤ r ^ (N + 1) * ∑' j : ℕ, r ^ j := mul_le_mul_of_nonneg_left
        (Summable.sum_le_tsum _ (fun j _ => pow_nonneg hr j) (summable_geometric_of_lt_one hr hr₁))
        (pow_nonneg hr _)
      _ = _ := by rw [tsum_geometric_of_lt_one hr hr₁, div_eq_mul_inv]
  simp only [wardHighPairs, Finset.sum_filter, Finset.sum_product]
  simp_rw [← Finset.sum_filter]
  exact (Finset.sum_le_sum (fun p _ => hrow p)).trans_eq (by simp)

/-- The numerical Ward defect after the exact low-degree coefficients cancel. -/
theorem numericalWard_defect (N : ℕ) (z d : ℕ → ℂ) {A B r : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hz : ∀ p ∈ Finset.range N, ‖z p‖ ≤ A * r ^ (p + 1))
    (hd : ∀ q ∈ Finset.range N, ‖d q‖ ≤ B * r ^ (q + 1)) :
    ‖∑ j ∈ wardHighPairs N, z j.1 * d j.2‖ ≤
      A * B * ((N : ℝ) * (r ^ (N + 1) / (1 - r))) := by
  refine (norm_sum_le _ _).trans ?_
  -- Bound the finite sum by the high-degree geometric majorant first.
  have hpoint : ∀ j ∈ wardHighPairs N,
      ‖z j.1 * d j.2‖ ≤ A * B * r ^ (j.1 + j.2 + 2) := by
    intro j hj
    have hj₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hj).1).1
    have hj₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hj).1).2
    rw [norm_mul, show j.1 + j.2 + 2 = (j.1 + 1) + (j.2 + 1) by omega, pow_add]
    exact (mul_le_mul (hz _ hj₁) (hd _ hj₂) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ j ∈ wardHighPairs N, A * B * r ^ (j.1 + j.2 + 2) := Finset.sum_le_sum hpoint
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (wardHighPairs_bound N hr hr₁) (mul_nonneg hA hB)

/-- Evaluation at physical coupling preserves the exact low-degree
cancellations and leaves precisely the high-degree cross terms. -/
theorem numericalWard_product (N : ℕ) (z d : ℕ → ℂ)
    (hcancel : (∑ p ∈ Finset.range N, z p) + (∑ q ∈ Finset.range N, d q) +
      (∑ j ∈ ((Finset.range N) ×ˢ (Finset.range N)).filter (fun j => ¬N < j.1 + j.2 + 2),
        z j.1 * d j.2) = 0) :
    (1 + ∑ p ∈ Finset.range N, z p) * (1 + ∑ q ∈ Finset.range N, d q) =
      1 + ∑ j ∈ wardHighPairs N, z j.1 * d j.2 := by
  have hproduct : (∑ p ∈ Finset.range N, z p) * (∑ q ∈ Finset.range N, d q) =
      ∑ j ∈ (Finset.range N) ×ˢ (Finset.range N), z j.1 * d j.2 := by
    rw [Finset.sum_product, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hpartition := Finset.sum_filter_add_sum_filter_not ((Finset.range N) ×ˢ (Finset.range N))
    (fun j => N < j.1 + j.2 + 2) (fun j => z j.1 * d j.2)
  rw [← hproduct] at hpartition
  unfold wardHighPairs
  linear_combination hcancel - hpartition

/-- Geometric decay beats the factor `N+1` in the numerical defect at
the physical cutoff `N = ⌊ℓ⌋`. This estimate applies whenever `ℓ ≤ N+1`. -/
theorem wardCutoff_rate (N : ℕ) {r ℓ : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hℓ : 0 < ℓ) (hN : ℓ ≤ (N : ℝ) + 1) :
    ((N : ℝ) + 1) * r ^ (N + 1) ≤ (1 - Real.sqrt r)⁻¹ ^ 2 / ℓ := by
  let t := Real.sqrt r
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₁ : t < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr hr₁
  have hsum : ((N : ℝ) + 1) * t ^ (N + 1) ≤ (1 - t)⁻¹ := by
    calc
      _ = ∑ _j ∈ Finset.range (N + 1), t ^ (N + 1) := by simp
      _ ≤ ∑ j ∈ Finset.range (N + 1), t ^ j := by
        apply Finset.sum_le_sum
        exact fun j hj => pow_le_pow_of_le_one ht ht₁.le (Finset.mem_range.mp hj).le
      _ ≤ ∑' j : ℕ, t ^ j := Summable.sum_le_tsum _ (fun j _ => pow_nonneg ht j)
        (summable_geometric_of_lt_one ht ht₁)
      _ = _ := tsum_geometric_of_lt_one ht ht₁
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ ((N : ℝ) + 1) * t ^ (N + 1)) hsum 2
  have hpower : (t ^ (N + 1)) ^ 2 = r ^ (N + 1) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hr]
  rw [mul_pow, hpower] at hsquare
  rw [le_div_iff₀ hℓ]
  exact (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ ((N : ℝ) + 1) * r ^ (N + 1))).trans
    (by simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using hsquare)

/-- A bound for the full mass derivative, given the susceptibility error
and the geometric bounds for the two series in the Ward product. -/
theorem numericalWard_stability (N : ℕ) (z d : ℕ → ℂ) {A B r error : ℝ} {β : ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr₁ : r < 1) (hβ : β ≠ 0)
    (hz : ∀ p ∈ Finset.range N, ‖z p‖ ≤ A * r ^ (p + 1))
    (hd : ∀ q ∈ Finset.range N, ‖d q‖ ≤ B * r ^ (q + 1))
    (hcancel : (∑ p ∈ Finset.range N, z p) + (∑ q ∈ Finset.range N, d q) +
      (∑ j ∈ ((Finset.range N) ×ˢ (Finset.range N)).filter (fun j => ¬N < j.1 + j.2 + 2),
        z j.1 * d j.2) = 0)
    (hD : ‖(1 + ∑ q ∈ Finset.range N, d q) - β⁻¹‖ ≤ error) :
    ‖(1 + ∑ p ∈ Finset.range N, z p) - β‖ ≤
      ‖β‖ * (A * B * ((N : ℝ) * (r ^ (N + 1) / (1 - r))) +
        (1 + A * (r / (1 - r))) * error) := by
  have hZ : ‖(1 + ∑ p ∈ Finset.range N, z p : ℂ)‖ ≤ 1 + A * (r / (1 - r)) := by
    have hsum : (∑ p ∈ Finset.range N, r ^ (p + 1)) ≤ r / (1 - r) := by
      simp_rw [pow_succ' r, ← Finset.mul_sum, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hr
      rw [← tsum_geometric_of_lt_one hr hr₁]
      exact Summable.sum_le_tsum _ (fun p _ => pow_nonneg hr p) (summable_geometric_of_lt_one hr hr₁)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    apply add_le_add_left
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hz).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hA
  refine (numericalWard_bound hβ (numericalWard_product N z d hcancel)).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add (numericalWard_defect N z d hA hB hr hr₁ hz hd) ?_)
    (norm_nonneg β)
  exact mul_le_mul hZ hD (norm_nonneg _) ((norm_nonneg _).trans hZ)

end PAM4D
