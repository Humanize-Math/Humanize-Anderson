import PAM4D.TorusNumericalParametrix
import PAM4D.ParametrixPositivity

/-!
# Positivity of the finite-cutoff physical torus generator

On the good event the exact numerical residual controls positivity
throughout the real coupling interval, on the common Fourier domain.
-/

open Filter Finset MeasureTheory Polynomial Set
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

theorem torusMultiplication_symmetric (U : C(PAMTorus L, ℂ)) (hU : ∀ x, conj (U x) = U x)
    (f g : PhysicalTorusL2 L) :
    ⟪f, torusMultiplication U g⟫_ℂ = ⟪torusMultiplication U f, g⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe U f, torusMultiplication_coe U g] with x hf hg
  rw [hf, hg, RCLike.inner_apply', RCLike.inner_apply', map_mul, hU]
  ring

theorem evalRealOperatorPolynomial_torusPotential (X : PhysicalTorusOperator L) (Q : Finset ℕ)
    (B : ℕ → PhysicalTorusOperator L) (v : ℝ) :
    evalRealOperatorPolynomial v (torusPotentialPolynomial X Q B) =
      v • X - ∑ q ∈ Q, (v ^ (2 * q)) • B q := by
  simp only [torusPotentialPolynomial, map_sub, map_sum, evalRealOperatorPolynomial_monomial, pow_one]

theorem torusNumericalPotential_eval (X : C(PAMTorus L, ℂ)) (Q : Finset ℕ)
    (C : ℕ → ℝ) (v : ℝ) :
    -(evalRealOperatorPolynomial v (torusPotentialPolynomial (torusMultiplication X) Q
      (fun q ↦ torusMultiplication (ContinuousMap.const (PAMTorus L) (C q : ℂ))))) =
      torusMultiplication ((∑ q ∈ Q, ((v ^ (2 * q) : ℝ) : ℂ) • ContinuousMap.const (PAMTorus L) (C q : ℂ)) -
        (v : ℂ) • X) := by
  rw [evalRealOperatorPolynomial_torusPotential, neg_sub]
  simp only [← torusMultiplicationCLM_apply, map_sub, map_sum, map_smul]
  rfl

/-- Positivity of the genuine mass-one operator with a continuous real
potential and real counterterms, on the whole numerical coupling path. -/
theorem torusNumericalParametrix_positive (N : ℕ) (X : C(PAMTorus L, ℂ)) (hX : ∀ x, conj (X x) = X x)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (Cbare : ℕ → ℝ) :
    let ξ := torusMultiplication X
    let B (q : ℕ) := torusMultiplication (ContinuousMap.const (PAMTorus L) (Cbare q : ℂ))
    let U := torusPotentialPolynomial ξ Q B
    let F := torusParametrixPolynomial N (torusFreeResolvent 1 (by simp)) U
    let T (v : ℝ) := -(v ^ (1 + N) • (ξ * F.coeff N)) +
      ∑ p ∈ residualBarePairs N Q, v ^ (2 * p.1 + p.2) • (B p.1 * F.coeff p.2)
    (∀ v ∈ Icc (0 : ℝ) 1, ‖T v‖ < 1) →
    ∀ v ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ ∀ f : torusFreeDomain L,
      c * ‖(f : PhysicalTorusL2 L)‖ ^ 2 ≤
        (⟪(f : PhysicalTorusL2 L), torusFreeGenerator L f - evalRealOperatorPolynomial v U f⟫_ℂ).re := by
  intro ξ B U F T hT
  let S := Icc (0 : ℝ) 1
  letI : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Icc
  let s₀ : S := ⟨0, le_rfl, zero_le_one⟩
  have h₁ : 0 < (1 : ℂ).re := by simp
  let G := torusFreeResolvent (L := L) 1 h₁
  let J := (1 : (PhysicalTorusOperator L)[X]) + finiteVertex N (U * Polynomial.C G) 1
  let R (v : S) := evalRealOperatorPolynomial v (retainedPolynomial N J)
  let P (v : S) := (torusFreeResolventDomain (L := L) 1 h₁).comp (R v).toLinearMap
  let Pb (v : S) := G.comp (R v)
  let V (v : S) := -(evalRealOperatorPolynomial v U)
  have hV : Continuous V := by
    unfold V U
    simp only [evalRealOperatorPolynomial_torusPotential]
    have hv : Continuous ((↑) : S → ℝ) := continuous_subtype_val
    exact ((hv.smul continuous_const).sub (continuous_finset_sum _ (fun q _ ↦
      (hv.pow _).smul continuous_const))).neg
  have hSym (v : S) (f g : torusFreeDomain L) :
      ⟪(f : PhysicalTorusL2 L), torusFreeGenerator L g + V v g⟫_ℂ =
        ⟪torusFreeGenerator L f + V v f, (g : PhysicalTorusL2 L)⟫_ℂ := by
    rw [inner_add_right, inner_add_left, torusFreeGenerator_symmetric]
    congr 1
    dsimp only [V, U, ξ, B]
    rw [torusNumericalPotential_eval]
    refine torusMultiplication_symmetric _ (fun x ↦ ?_) _ _
    simp only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.const_apply, map_sub, map_sum, map_mul, Complex.conj_ofReal, hX]
  have hRes (v : S) (f : PhysicalTorusL2 L) :
      torusFreeGenerator L (P v f) + V v (P v f) = f + T v f := by
    have h := torusNumericalParametrix_left_residual N ξ Q B hQ v 1 h₁ f
    simpa only [P, R, J, U, V, G, T, F, sub_self, zero_smul, add_zero,
      ContinuousLinearMap.neg_apply, sub_eq_add_neg] using h
  have hStart (f : torusFreeDomain L) :
      0 ≤ (⟪(f : PhysicalTorusL2 L), torusFreeGenerator L f + V s₀ f⟫_ℂ).re := by
    unfold V U
    rw [evalRealOperatorPolynomial_torusPotential]
    have hv : (s₀ : ℝ) = 0 := rfl
    rw [hv, zero_smul, sum_eq_zero fun q hq ↦ by rw [zero_pow (by have := hQ q hq; omega), zero_smul]]
    simpa only [sub_zero, neg_zero, ContinuousLinearMap.zero_apply, add_zero] using
      (sq_nonneg ‖(f : PhysicalTorusL2 L)‖).trans (torusFreeGenerator_re_ge_norm_sq f)
  have h := continuous_positive_of_small_parametrix s₀ (torusFreeGenerator L) V hV P Pb (fun v ↦ T v)
    (fun _ _ ↦ rfl) hRes (fun v ↦ hT v v.property) hSym hStart
  intro v hv
  simpa only [V, ContinuousLinearMap.neg_apply, sub_eq_add_neg] using h ⟨v, hv⟩

end PAM4D
