import PAM4D.CouplingHomotopy
import PAM4D.VertexCoefficientPath
import PAM4D.UVWordCoefficients
import PAM4D.TaggedMean

/-! Bare coefficients of the actual triangular terminal normalization. -/

open Filter Finset MeasureTheory Polynomial Set
open scoped BigOperators Polynomial Interval Topology

noncomputable section

namespace PAM4D

section BarePolynomial

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Scalar bare polynomial read from the corrections of the triangular
terminal normalization, retaining the degrees used by the finite vertex. -/
def normalizedBarePolynomial (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R) (N : ℕ) (G : R)
    (W : R[X]) : ℂ[X] :=
  ∑ n ∈ range (N + 1), monomial n
    (M ((W - normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) W N).coeff n))

theorem normalizedBarePolynomial_coeff (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R) (N : ℕ)
    (G : R) (W : R[X]) {d : ℕ} (hd : d ≤ N) :
    (normalizedBarePolynomial M J N G W).coeff d =
      M ((W - normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) W N).coeff d) := by
  unfold normalizedBarePolynomial
  rw [finset_sum_coeff, sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  · simp
  · intro j _ hj
    simp [coeff_monomial, hj]

theorem normalizedBarePolynomial_corrects (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R)
    (hMJ : ∀ c, M (J c) = c) (N : ℕ) (G : R) (W : R[X]) {d : ℕ} (hd : d ≤ N) :
    W.coeff d - (normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) W N).coeff d =
      J ((normalizedBarePolynomial M J N G W).coeff d) := by
  obtain ⟨c, hc⟩ := normalizedPotential_scalar M.toAddMonoidHom J.toAddMonoidHom N (C G) W N d
  change (normalizedPotential M.toAddMonoidHom J.toAddMonoidHom N (C G) W N).coeff d - W.coeff d = J c at hc
  rw [normalizedBarePolynomial_coeff M J N G W hd, coeff_sub, ← neg_sub, hc, map_neg, hMJ, map_neg]

theorem normalizedBarePolynomial_rescale_coeff (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R)
    (N : ℕ) (G : R) (W : R[X]) (v : ℝ) {d : ℕ} (hd : d ≤ N) :
    (normalizedBarePolynomial M J N G (rescaleCoupling v W)).coeff d =
      v ^ d • (normalizedBarePolynomial M J N G W).coeff d := by
  rw [normalizedBarePolynomial_coeff M J N G (rescaleCoupling v W) hd,
    normalizedBarePolynomial_coeff M J N G W hd,
    normalizedPotential_rescaleCoupling, ← map_sub, rescaleCoupling_coeff, LinearMap.map_smul]

/-- A reference coefficient-sum estimate gives the individual physical
bare bounds after genuine homogeneity of the normalized potential. -/
theorem normalizedBarePolynomial_scaled_coefficient_le (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R)
    (N : ℕ) (G : R) (W : R[X]) {A gRef v ε : ℝ} (hε : 0 < ε)
    (hReference : uvTruncatedCoefficientL1 N (normalizedBarePolynomial M J N G W) ≤ A * gRef ^ 2)
    {q : ℕ} (hq : 1 ≤ q) (hqN : 2 * q ≤ N) :
    ‖(ε⁻¹ ^ 2 : ℝ) • (normalizedBarePolynomial M J N G (rescaleCoupling v W)).coeff (2 * q)‖ ≤
      A * ε⁻¹ ^ 2 * (v * gRef) ^ 2 * |v| ^ (2 * q - 2) := by
  have hCoeff :
      ‖(normalizedBarePolynomial M J N G W).coeff (2 * q)‖ ≤ A * gRef ^ 2 :=
    (Finset.single_le_sum (f := fun n => ‖(normalizedBarePolynomial M J N G W).coeff n‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega) : 2 * q ∈ range (N + 1))).trans hReference
  rw [normalizedBarePolynomial_rescale_coeff M J N G W v hqN, norm_smul, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCoeff (by positivity)) (by positivity)).trans_eq ?_
  have hPow : |v| ^ (2 * q) = v ^ 2 * |v| ^ (2 * q - 2) := by
    nth_rw 1 [show 2 * q = 2 + (2 * q - 2) by omega]
    rw [pow_add, sq_abs]
  rw [hPow]
  ring

theorem normalizedBarePolynomial_physical_coefficient_le (M : R →ₗ[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R)
    (N : ℕ) (G : R) (W : R[X]) {A gRef v ε : ℝ} (hε : 0 < ε)
    (hReference : uvTruncatedCoefficientL1 N (ε ^ 2 • normalizedBarePolynomial M J N G W) ≤ A * gRef ^ 2)
    {q : ℕ} (hq : 1 ≤ q) (hqN : 2 * q ≤ N) :
    ‖(normalizedBarePolynomial M J N G (rescaleCoupling v W)).coeff (2 * q)‖ ≤
      A * ε⁻¹ ^ 2 * (v * gRef) ^ 2 * |v| ^ (2 * q - 2) := by
  have hCoeff :
      ‖(ε ^ 2 • normalizedBarePolynomial M J N G W).coeff (2 * q)‖ ≤ A * gRef ^ 2 :=
    (Finset.single_le_sum (f := fun n => ‖(ε ^ 2 • normalizedBarePolynomial M J N G W).coeff n‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega) : 2 * q ∈ range (N + 1))).trans hReference
  rw [coeff_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hCoeff
  have hRef : ‖(normalizedBarePolynomial M J N G W).coeff (2 * q)‖ ≤ A * ε⁻¹ ^ 2 * gRef ^ 2 := by
    rw [show A * ε⁻¹ ^ 2 * gRef ^ 2 = A * gRef ^ 2 / ε ^ 2 by rw [inv_pow]; ring]
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    rwa [mul_comm]
  rw [normalizedBarePolynomial_rescale_coeff M J N G W v hqN, norm_smul, Real.norm_eq_abs, abs_pow]
  refine (mul_le_mul_of_nonneg_left hRef (by positivity)).trans_eq ?_
  have hPow : |v| ^ (2 * q) = v ^ 2 * |v| ^ (2 * q - 2) := by
    nth_rw 1 [show 2 * q = 2 + (2 * q - 2) by omega]
    rw [pow_add, sq_abs]
  rw [hPow]
  ring

end BarePolynomial

section TerminalPath

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Local mean on the logarithmic radius scale for a retained coefficient
of the genuine finite vertex. -/
def normalizedBareLocalMean (N : ℕ) (U : R[X]) (K : ℝ → R) (M : R →L[ℝ] ℂ)
    (ε : ℝ) (d : ℕ) (t : ℝ) : ℂ :=
  (ε ^ 2 * Real.exp (2 * t)) • M ((finiteVertex (N + 1) U (C (K t))).coeff d)

/-- Quadratic forcing of the local mean after rescaling the radius. -/
def normalizedBareLocalSource (N : ℕ) (U : R[X]) (K H : ℝ → R) (M : R →L[ℝ] ℂ)
    (ε : ℝ) (d : ℕ) (t : ℝ) : ℂ :=
  let V := finiteVertex (N + 1) U (C (K t))
  (ε ^ 2 * Real.exp (2 * t)) • M ((V * C (H t) * V).coeff d)

theorem normalizedBareLocalMean_hasDerivAt (N : ℕ) (U : R[X]) (hU : VanishesBelow 1 U)
    {K H : ℝ → R} (M : R →L[ℝ] ℂ) (ε : ℝ) {d : ℕ} (hd : d ≤ N) {t : ℝ}
    (hK : HasDerivAt K (H t) t) :
    HasDerivAt (normalizedBareLocalMean N U K M ε d)
      ((2 : ℝ) • normalizedBareLocalMean N U K M ε d t + normalizedBareLocalSource N U K H M ε d t) t := by
  have h := finiteVertex_coefficient_hasDerivAt (N := N + 1) (n := d) (by omega) U hU hK
  have hMass := M.hasFDerivAt.comp_hasDerivAt t h
  have hRad := (((hasDerivAt_id t).const_mul (2 : ℝ)).exp.const_mul (ε ^ 2))
  convert hRad.smul hMass using 1
  simp only [normalizedBareLocalMean, normalizedBareLocalSource, id_eq, mul_one, smul_smul,
    ContinuousLinearMap.comp_apply]
  rw [show ε ^ 2 * (Real.exp (2 * t) * 2) = 2 * (ε ^ 2 * Real.exp (2 * t)) by ring]
  simp only [Function.comp_apply, add_comm]

private theorem terminalBareMean_norm_sum_le {ι : Type*} (S : Finset ι) {a f : ι → ℝ → ℂ}
    {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hf : ∀ i ∈ S, Continuous (f i))
    (ha : ∀ i ∈ S, ∀ t ∈ Icc 0 T, HasDerivAt (a i) ((2 : ℝ) • a i t + f i t) t)
    (hTerm : ∀ i ∈ S, a i T = 0)
    (hSource : ∀ t ∈ Icc 0 T, (∑ i ∈ S, ‖f i t‖) ≤ D) :
    (∑ i ∈ S, ‖a i 0‖) ≤ D / 2 := by
  let E (t : ℝ) := Real.exp (-2 * t)
  have hEc : Continuous E := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hPoint (i : ι) (hi : i ∈ S) : ‖a i 0‖ ≤ ∫ t in (0 : ℝ)..T, E t * ‖f i t‖ := by
    rw [taggedMeanDefect_backward hT (hf i hi) (ha i hi), hTerm i hi]
    simp only [mul_zero, Real.exp_zero, one_smul, smul_zero, zero_sub, norm_neg]
    simpa only [E, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] using
      (intervalIntegral.norm_integral_le_integral_norm (f := fun t => E t • f i t) hT)
  calc
    _ ≤ ∑ i ∈ S, ∫ t in (0 : ℝ)..T, E t * ‖f i t‖ := sum_le_sum hPoint
    _ = ∫ t in (0 : ℝ)..T, E t * ∑ i ∈ S, ‖f i t‖ := by
      rw [← intervalIntegral.integral_finset_sum (fun i hi => (hEc.mul (hf i hi).norm).intervalIntegrable _ _)]
      simp_rw [mul_sum]
    _ ≤ ∫ t in (0 : ℝ)..T, D * E t := by
      apply intervalIntegral.integral_mono_on hT
      · exact (hEc.mul (continuous_finset_sum _ (fun i hi => (hf i hi).norm))).intervalIntegrable _ _
      · exact ((continuous_const : Continuous (fun _ : ℝ => D)).mul hEc).intervalIntegrable _ _
      · intro t ht
        rw [mul_comm D]
        exact mul_le_mul_of_nonneg_left (hSource t ht) (Real.exp_nonneg _)
    _ ≤ D / 2 := by
      rw [intervalIntegral.integral_const_mul, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hD
      simpa only [E, sub_zero, one_div] using (backward_mean_kernel_mass (t := 0) (T := T))

/-- The actual terminal-normalized bare polynomial is bounded by the
entry cancellation and the quadratic source along the finite vertex.
The continuous source cost has no factor of the terminal clock length. -/
theorem normalizedBarePolynomial_reference_L1_le
    (N : ℕ) (G : R) (W : R[X]) (hW : VanishesBelow 1 W)
    (M : R →L[ℝ] ℂ) (J : ℂ →ₗ[ℝ] R) (hMJ : ∀ c, M (J c) = c)
    {K H : ℝ → R} {ε T D E : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hK : ∀ t ∈ Icc 0 T, HasDerivAt K (H t) t) (hG : K T = G)
    (hEntry : let U := normalizedPotential M.toLinearMap.toAddMonoidHom J.toAddMonoidHom N (C G) W N
      let Q := ε ^ 2 • normalizedBarePolynomial M.toLinearMap J N G W
      (∑ d ∈ range (N + 1), ‖normalizedBareLocalMean N U K M ε d 0 + Q.coeff d‖) ≤ E)
    (hSourceContinuous : let U := normalizedPotential M.toLinearMap.toAddMonoidHom J.toAddMonoidHom N (C G) W N
      ∀ d ≤ N, Continuous (normalizedBareLocalSource N U K H M ε d))
    (hSource : let U := normalizedPotential M.toLinearMap.toAddMonoidHom J.toAddMonoidHom N (C G) W N
      ∀ t ∈ Icc 0 T, (∑ d ∈ range (N + 1), ‖normalizedBareLocalSource N U K H M ε d t‖) ≤ D) :
    uvTruncatedCoefficientL1 N (ε ^ 2 • normalizedBarePolynomial M.toLinearMap J N G W) ≤ E + D / 2 := by
  let U := normalizedPotential M.toLinearMap.toAddMonoidHom J.toAddMonoidHom N (C G) W N
  let Q := ε ^ 2 • normalizedBarePolynomial M.toLinearMap J N G W
  let a := normalizedBareLocalMean N U K M ε
  let f := normalizedBareLocalSource N U K H M ε
  have hNor := normalizedPotential_normalization M.toLinearMap.toAddMonoidHom J.toAddMonoidHom hMJ N (C G) W hW N
  have hTerminal (d : ℕ) (hd : d ∈ range (N + 1)) : a d T = 0 := by
    have hdN : d ≤ N := Nat.le_of_lt_succ (mem_range.mp hd)
    have hMass : M ((finiteVertex (N + 1) U (C (K T))).coeff d) = 0 := by
      rw [hG]
      by_cases h0 : d = 0
      · have hV : VanishesBelow 1 U := hNor.1
        have hSum : (finiteVertex (N + 1) U (C G)).coeff 0 = 0 := by
          rw [finiteVertex_eq_sum, finset_sum_coeff]
          exact sum_eq_zero fun j _ => vertexTerm_vanishesBelow hV j 0 (Nat.zero_lt_succ _)
        rw [h0, hSum, map_zero]
      · exact hNor.2 d (by omega) hdN
    rw [show a d T = (ε ^ 2 * Real.exp (2 * T)) • M ((finiteVertex (N + 1) U (C (K T))).coeff d) from rfl,
      hMass, smul_zero]
  have hLocal := terminalBareMean_norm_sum_le (range (N + 1)) hD hT
    (a := a) (f := f) (fun d hd => hSourceContinuous d (Nat.le_of_lt_succ (mem_range.mp hd)))
    (fun d hd t ht => normalizedBareLocalMean_hasDerivAt N U hNor.1 M ε
      (Nat.le_of_lt_succ (mem_range.mp hd)) (hK t ht)) hTerminal hSource
  change (∑ d ∈ range (N + 1), ‖Q.coeff d‖) ≤ _
  calc
    _ ≤ ∑ d ∈ range (N + 1), (‖a d 0 + Q.coeff d‖ + ‖a d 0‖) := by
      apply sum_le_sum
      intro d _
      rw [← norm_neg (a d 0)]
      convert norm_add_le (a d 0 + Q.coeff d) (-a d 0) using 2
      abel
    _ ≤ E + D / 2 := by rw [sum_add_distrib]; exact add_le_add hEntry hLocal

end TerminalPath

end PAM4D
