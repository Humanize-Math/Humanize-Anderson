import PAM4D.TorusTerminalHolomorphy
import PAM4D.WardEvenCoefficients
import PAM4D.TorusTerminalNormalization

/-!
# Finite Ward identity for the actual microscopic normalization
-/

open Filter Function Finset MeasureTheory Metric Polynomial Set
open scoped BigOperators ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => PhysicalTorusOperator L

private theorem halfMassBall_le_re {m z : ℂ} (hz : z ∈ closedBall m (m.re / 2)) : m.re / 2 ≤ z.re := by
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev z m] at hz
  have hr := Complex.abs_re_le_norm (m - z)
  rw [Complex.sub_re] at hr
  linarith [(le_abs_self (m.re - z.re)).trans (hr.trans hz)]

set_option maxHeartbeats 1300000 in
/-- The finite Ward convolution holds for the actual normalized scalar
counterterms throughout the right mass half-plane. -/
theorem torusNormalizedMassWard_coeff (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAm : StronglyMeasurable A) (hMom : ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ n) P)
    (N j : ℕ) (hj : j ≤ N) (g : ℝ) {m : ℂ} (hm : 0 < m.re) :
    let b := torusNormalizedBareMassPolynomial A hAm hMom N g
    let S := (range (N / 2 + 1)).erase (0 : ℕ)
    let B (q : ℕ) (z : ℂ) := (b z).coeff (2 * q)
    let F (ω : Ω) := torusMassParametrix (N + 1) (torusMultiplication ((g : ℂ) • A ω)) S B m
    (torusMassWardFactor S (fun q ↦ deriv (B q) m) * torusSusceptibilityPolynomial P (N + 1) F m).coeff j =
      (1 : ℂ[X]).coeff j := by
  intro b S B F
  let D (q : ℕ) := deriv (B q)
  let X (ω : Ω) := torusScaledNoiseOperator (g : ℂ) (A ω)
  let r := m.re / 2
  have hEqX (ω : Ω) : X ω = torusMultiplication ((g : ℂ) • A ω) := by
    change (g : ℂ) • torusMultiplicationCLM (A ω) = _
    rw [← torusMultiplicationCLM_apply, map_smul]
  have hr : 0 < r := half_pos hm
  have hS (q : ℕ) (hq : q ∈ S) : 0 < q := Nat.pos_of_ne_zero (Finset.mem_erase.mp hq).1
  have hDiff (q : ℕ) : DifferentiableOn ℂ (B q) rightMassHalfPlane :=
    torusNormalizedBareMassPolynomial_differentiableOn A hAm hMom g (2 * q) N
  have hDomain : closedBall m r ⊆ rightMassHalfPlane := fun z hz ↦ hr.trans_le (halfMassBall_le_re hz)
  have hDeriv (q : ℕ) (z : ℂ) (hz : z ∈ ball m r) : HasDerivAt (B q) (D q z) z := by
    let hz₀ := hDomain (ball_subset_closedBall hz)
    exact ((hDiff q z hz₀).differentiableAt (isOpen_rightMassHalfPlane.mem_nhds hz₀)).hasDerivAt
  have hX : StronglyMeasurable X := torusScaledNoiseOperator_stronglyMeasurable _ hAm
  have hXInt (p : ℕ) : Integrable (fun ω ↦ (1 + ‖X ω‖) ^ p) P := by
    have hC : 0 ≤ 1 + ‖(g : ℂ)‖ := by positivity
    refine ((hMom p).const_mul ((1 + ‖(g : ℂ)‖) ^ p)).mono' (hX.norm.const_add 1 |>.pow p |>.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    refine (add_le_add_left (torusScaledNoiseOperator_norm_le (g : ℂ) (A ω)) 1).trans ?_
    nlinarith [norm_nonneg (A ω), norm_nonneg (g : ℂ)]
  have hF (q : ℕ) : ContinuousOn (fun z ↦ (-B q z) • (1 : Op)) (closedBall m r) :=
    (((hDiff q).continuousOn.mono hDomain).neg).smul continuousOn_const
  have hD (q : ℕ) : ContinuousOn (fun z ↦ D q z • (1 : Op)) (closedBall m r) :=
    (((hDiff q).deriv isOpen_rightMassHalfPlane).continuousOn.mono hDomain).smul continuousOn_const
  have hBndF (q : ℕ) := (isCompact_closedBall m r).exists_bound_of_continuousOn (hF q)
  have hBndD (q : ℕ) := (isCompact_closedBall m r).exists_bound_of_continuousOn (hD q)
  choose bF hbF using hBndF
  choose bD hbD using hBndD
  let K := 1 + r⁻¹ + ∑ q ∈ S, (max 0 (bF q) + max 0 (bD q))
  have hrInv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hSum0 : 0 ≤ ∑ q ∈ S, (max 0 (bF q) + max 0 (bD q)) :=
    Finset.sum_nonneg fun q _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hK : 1 ≤ K := by dsimp only [K]; linarith
  have hB₀ (q : ℕ) (hq : q ∈ S) : max 0 (bF q) + max 0 (bD q) ≤ K := by
    refine (Finset.single_le_sum (f := fun q ↦ max 0 (bF q) + max 0 (bD q))
      (fun p _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _)) hq).trans ?_
    dsimp only [K]
    linarith
  have hKF (q : ℕ) (hq : q ∈ S) (z : ℂ) (hz : z ∈ ball m r) : ‖(-B q z) • (1 : Op)‖ ≤ K :=
    (hbF q z (ball_subset_closedBall hz)).trans ((le_max_right _ _).trans
      ((le_add_of_nonneg_right (le_max_left 0 (bD q))).trans (hB₀ q hq)))
  have hKD (q : ℕ) (hq : q ∈ S) (z : ℂ) (hz : z ∈ ball m r) : ‖D q z • (1 : Op)‖ ≤ K :=
    (hbD q z (ball_subset_closedBall hz)).trans ((le_max_right _ _).trans
      ((le_add_of_nonneg_left (le_max_left 0 (bF q))).trans (hB₀ q hq)))
  have hzRe (z : ℂ) (hz : z ∈ ball m r) : 0 < z.re := hDomain (ball_subset_closedBall hz)
  have hzG (z : ℂ) (hz : z ∈ ball m r) : ‖torusFreeMassResolvent (L := L) z‖ ≤ K := by
    rw [torusFreeMassResolvent, dif_pos (hzRe z hz)]
    refine (torusFreeResolvent_norm_le z (hzRe z hz)).trans ((inv_anti₀ hr (halfMassBall_le_re (ball_subset_closedBall hz))).trans ?_)
    dsimp only [K]
    linarith
  have hNorm (z : ℂ) (hz : z ∈ ball m r) :
      (∫ ω, torusOperatorKernelCoeff ((torusMassParametrix (N + 1) (X ω) S B z).coeff j) 0 0 ∂P) =
        if j = 0 then z⁻¹ else 0 := by
    have hz₀ := hzRe z hz
    have hzU : 0 < (z * 1).re := by simpa only [mul_one] using hz₀
    have hK := angledResolventHeat4_integrable L (u := 1) norm_one (by norm_num) z hzU
    have hQ := stochasticNormalizedBarePolynomial_eq_even_sum W hφ hM ξ hξ hV A hA hAm hMom
      (angledResolventHeat4 L 1 z) (angledResolventHeat4_measurable norm_one (by norm_num)) hK N g
    have hResolvent : torusContinuousMassResolvent (L := L) z =
        uvBoundedConvolution volume (angledResolventHeat4 L 1 z) hK := by
      rw [torusContinuousMassResolvent, dif_pos hz₀]
      rfl
    have hBare : (∑ q ∈ S, monomial (2 * q) (B q z)) = stochasticNormalizedBarePolynomial A hAm hMom
        (0 : T) N (uvBoundedConvolution volume (angledResolventHeat4 L 1 z) hK) g := by
      dsimp only [B, b, S, torusNormalizedBareMassPolynomial]
      rw [hResolvent]
      exact hQ.symm
    simpa only [hEqX] using torusMassParametrix_expected_constantMode W hφ hM ξ hξ hV A hA hAm hMom
      norm_one (by norm_num) hzU hz₀ N j g hj S hS B hBare
  simpa only [D, F, hEqX] using torusMassWard_coeff (N + 1) j (hj.trans (Nat.le_succ N)) X hX hXInt S hS B D hr hK hzRe hzG
    hKF hKD (fun q _ z hz ↦ hDeriv q z hz) hNorm

/-- Index the retained positive even Ward coefficients by consecutive degrees. -/
theorem torusMassWardFactor_range_even (N : ℕ) (B : ℕ → ℂ) :
    torusMassWardFactor ((range ((2 * N + 1) / 2 + 1)).erase 0) B =
      evenWardPolynomial N (fun q ↦ B (q + 1)) := by
  classical
  have hN : (2 * N + 1) / 2 = N := by omega
  rw [hN, torusMassWardFactor, evenWardPolynomial]
  congr 1
  have h := Finset.sum_erase_add (range (N + 1)) (fun q ↦ monomial (2 * q) (B q))
    (show (0 : ℕ) ∈ range (N + 1) from Finset.mem_range.mpr (by omega))
  rw [Finset.sum_range_succ'] at h
  exact add_right_cancel h

/-- The zeroth susceptibility coefficient of the physical parametrix is one. -/
theorem torusMassParametrix_susceptibility_coeff_zero (N : ℕ) (X : Ω → Op) (S : Finset ℕ)
    (hS : ∀ q ∈ S, 0 < q) (B : ℕ → ℂ → ℂ) (m : ℂ) (hm : 0 < m.re) :
    (torusSusceptibilityPolynomial P N (fun ω ↦ torusMassParametrix N (X ω) S B m) m).coeff 0 = 1 := by
  have hMode : torusFreeResolvent (L := L) m hm (torusOperatorMode L 0) = m⁻¹ • torusOperatorMode L 0 := by
    rw [torusFreeResolvent_mode]
    simp [torusFreeResolventSymbol, periodicFrequency, squareSum, gridPoint]
  have hm₀ : m ≠ 0 := by intro h; simp [h] at hm
  have hG : torusOperatorKernelCoeff (torusFreeResolvent (L := L) m hm ^ 2) 0 0 = m⁻¹ ^ 2 := by
    rw [torusOperatorKernelCoeff, pow_two, ContinuousLinearMap.mul_apply, hMode, map_smul, hMode, inner_smul_right,
      inner_smul_right, ← mul_assoc, ← pow_two]
    have h := (orthonormal_iff_ite.mp (torusOperatorMode_orthonormal L)) 0 0
    rw [if_pos rfl] at h
    rw [h, mul_one]
  rw [torusSusceptibilityPolynomial_coeff N 0 (Nat.zero_le _)]
  have hF (ω : Ω) : (torusMassParametrix N (X ω) S B m).coeff 0 = torusFreeResolvent m hm := by
    rw [torusMassParametrix, torusFreeMassResolvent, dif_pos hm]
    exact PAM4D.torusParametrix_coeff_zero _ _ _ _ _ hS
  have hSquare (ω : Ω) : (torusMassParametrix N (X ω) S B m ^ 2).coeff 0 =
      torusFreeResolvent m hm ^ 2 := by rw [pow_two, mul_coeff_zero, hF, pow_two]
  simp only [hSquare, hG, integral_const, measureReal_univ_eq_one, one_smul]
  rw [← mul_pow, mul_inv_cancel₀ hm₀, one_pow]

set_option maxHeartbeats 850000 in
/-- The exact microscopic Ward identity yields the numerical high-degree
defect, without replacing the cutoff polynomial by an infinite inverse. -/
theorem torusNormalizedWard_numeric_cancellation (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAm : StronglyMeasurable A) (hMom : ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ n) P)
    (N : ℕ) (g : ℝ) {m : ℂ} (hm : 0 < m.re) :
    let b := torusNormalizedBareMassPolynomial A hAm hMom (2 * N + 1) g
    let S := (range ((2 * N + 1) / 2 + 1)).erase (0 : ℕ)
    let B (q : ℕ) (z : ℂ) := (b z).coeff (2 * q)
    let F (ω : Ω) := torusMassParametrix (2 * N + 2) (torusMultiplication ((g : ℂ) • A ω)) S B m
    let D := torusSusceptibilityPolynomial P (2 * N + 2) F m
    let z (p : ℕ) := deriv (B (p + 1)) m
    let d (q : ℕ) := D.coeff (2 * (q + 1))
    (1 + ∑ p ∈ range N, z p) * (1 + ∑ q ∈ range N, d q) =
      1 + ∑ j ∈ wardHighPairs N, z j.1 * d j.2 := by
  intro b S B F D z d
  have hS (q : ℕ) (hq : q ∈ S) : 0 < q := Nat.pos_of_ne_zero (Finset.mem_erase.mp hq).1
  have hD₀ : D.coeff 0 = 1 := torusMassParametrix_susceptibility_coeff_zero (2 * N + 2)
    (fun ω ↦ torusMultiplication ((g : ℂ) • A ω)) S hS B m hm
  have hWard (n : ℕ) (hn₀ : 0 < n) (hn : n ≤ N) : (evenWardPolynomial N z * D).coeff (2 * n) = 0 := by
    have h := torusNormalizedMassWard_coeff W hφ hM ξ hξ hV A hA hAm hMom (2 * N + 1) (2 * n) (by omega) g hm
    dsimp only at h
    rw [torusMassWardFactor_range_even] at h
    simpa only [coeff_one, if_neg (show 2 * n ≠ 0 by omega), Nat.add_assoc] using h
  exact numericalWard_product N z d (evenWardPolynomial_numeric_cancellation N z D hD₀ hWard)

end PAM4D
