import PAM4D.TorusNumericalParametrix
import PAM4D.ConstantNoiseMode

/-!
# First retained coefficient at the constant Fourier mode

Both exterior Green multipliers contribute exactly `m⁻¹`. The
physical Haar normalization converts the first coefficient into the
same constant white-noise coordinate used in integration by parts.
-/

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

theorem torusParametrixPolynomial_coeff_one (N : ℕ) (hN : 0 < N) (G X : PhysicalTorusOperator L)
    (Q : Finset ℕ) (B : ℕ → PhysicalTorusOperator L) (hQ : ∀ q ∈ Q, 0 < q) :
    (torusParametrixPolynomial N G (torusPotentialPolynomial X Q B)).coeff 1 = G * X * G := by
  let U := torusPotentialPolynomial X Q B
  have hZero : U.coeff 0 = 0 := by
    have hS : (∑ q ∈ Q, monomial (2 * q) (B q)).coeff 0 = 0 := by
      rw [finset_sum_coeff]
      exact sum_eq_zero fun q hq ↦ by rw [coeff_monomial, if_neg (by have := hQ q hq; omega)]
    rw [show U = monomial 1 X - ∑ q ∈ Q, monomial (2 * q) (B q) from rfl, coeff_sub, hS]
    simp
  have hU : VanishesBelow 1 U := by intro n hn; rwa [show n = 0 by omega]
  have hHead : U.coeff 1 = X := by
    have hS : (∑ q ∈ Q, monomial (2 * q) (B q)).coeff 1 = 0 := by
      rw [finset_sum_coeff]
      exact sum_eq_zero fun q _ ↦ by rw [coeff_monomial, if_neg (by omega)]
    rw [show U = monomial 1 X - ∑ q ∈ Q, monomial (2 * q) (B q) from rfl, coeff_sub, hS]
    simp
  have hVertex : (finiteVertex N U (C G)).coeff 1 = X := by
    rw [finiteVertex_eq_sum, finset_sum_coeff, sum_eq_single_of_mem 0 (mem_range.mpr hN)]
    · simpa only [pow_zero, one_mul] using hHead
    · intro j _ hj
      exact vertexTerm_vanishesBelow hU j 1 (by omega)
  rw [torusParametrixPolynomial_eq, coeff_add, coeff_mul_C, coeff_C_mul, hVertex]
  simp

theorem torusOperatorMode_zero_coe :
    ⇑(torusOperatorMode L 0) =ᵐ[volume] fun _ ↦ ((L⁻¹ ^ 2 : ℝ) : ℂ) := by
  refine (torusOperatorMode_coe (L := L) 0).trans (.of_forall fun x ↦ ?_)
  simp [torusOperatorModeFn, fourier_zero]

theorem torusOperatorKernelCoeff_zero_multiplication (X : C(PAMTorus L, ℂ)) :
    torusOperatorKernelCoeff (torusMultiplication X) 0 0 = ((L⁻¹ ^ 4 : ℝ) : ℂ) * ∫ x, X x := by
  rw [torusOperatorKernelCoeff, MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [torusOperatorMode_zero_coe (L := L), torusMultiplication_coe X (torusOperatorMode L 0)] with x hx hX
  rw [hX, hx, RCLike.inner_apply', Complex.conj_ofReal]
  push_cast
  ring

private theorem torusFreeResolvent_apply_zero (m : ℂ) (hm : 0 < m.re) :
    torusFreeResolvent m hm (torusOperatorMode L 0) = m⁻¹ • torusOperatorMode L 0 := by
  let e := torusOperatorFourierBasis L
  apply e.repr.injective
  ext k
  have h₀ : (torusOperatorFourierBasis L).repr (torusOperatorMode L 0) k = if k = 0 then 1 else 0 := by
    classical
    have he := (torusOperatorFourierBasis L).repr_self (0 : Grid 4)
    rw [torusOperatorFourierBasis_apply] at he
    rw [he, lp.coeFn_single, Pi.single_apply]
  rw [show e = torusOperatorFourierBasis L from rfl, torusFreeResolvent_repr, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, h₀]
  by_cases hk : k = 0
  · simp [hk, torusFreeResolventSymbol, periodicFrequency, squareSum, gridPoint]
  · simp [hk]

theorem torusFirstParametrix_constantMode (N : ℕ) (hN : 0 < N) (m : ℂ) (hm : 0 < m.re)
    (X : C(PAMTorus L, ℂ)) (Q : Finset ℕ) (B : ℕ → PhysicalTorusOperator L) (hQ : ∀ q ∈ Q, 0 < q) :
    torusOperatorKernelCoeff ((torusParametrixPolynomial N (torusFreeResolvent m hm)
      (torusPotentialPolynomial (torusMultiplication X) Q B)).coeff 1) 0 0 =
      m⁻¹ ^ 2 * (((L⁻¹ ^ 4 : ℝ) : ℂ) * ∫ x, X x) := by
  rw [torusParametrixPolynomial_coeff_one N hN _ _ Q B hQ]
  have hCoeff (J : PhysicalTorusOperator L) :
      torusOperatorKernelCoeff J 0 0 = (torusOperatorFourierBasis L).repr (J (torusOperatorMode L 0)) 0 := by
    rw [HilbertBasis.repr_apply_apply, torusOperatorFourierBasis_apply, torusOperatorKernelCoeff]
  rw [hCoeff, ← torusOperatorKernelCoeff_zero_multiplication X, hCoeff,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, torusFreeResolvent_apply_zero]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, torusFreeResolvent_repr,
    torusFreeResolventSymbol, periodicFrequency, squareSum, gridPoint, Pi.zero_apply,
    Int.cast_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero,
    Complex.ofReal_zero, add_zero, pow_two]
  ring

/-- The unnormalized first-mode Fourier coefficient is the actual
constant white-noise coordinate times the two Green factors. -/
theorem torusFirstParametrix_whiteNoise_constantMode {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ x, |φ x| ≤ M) (hMass : ∫ x, φ x = 1)
    (ξ : PAMTorus L → Ω → ℝ) (hξm : Measurable (Function.uncurry ξ))
    (hξ : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM x))
    (K : Ω → ℝ) (hK : MemLp K 2 P) (hBound : ∀ x ω, |ξ x ω| ≤ K ω)
    (A : Ω → C(PAMTorus L, ℂ)) (g : ℝ) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (g * ξ x ω : ℝ))
    (N : ℕ) (hN : 0 < N) (m : ℂ) (hm : 0 < m.re)
    (Q : Finset ℕ) (B : ℕ → PhysicalTorusOperator L) (hQ : ∀ q ∈ Q, 0 < q) :
    ∀ᵐ ω ∂P, ((L ^ 4 : ℝ) : ℂ) * torusOperatorKernelCoeff ((torusParametrixPolynomial N (torusFreeResolvent m hm)
      (torusPotentialPolynomial (torusMultiplication (A ω)) Q B)).coeff 1) 0 0 =
      g * m⁻¹ ^ 2 * (L ^ 2 : ℝ) * (W.evaluate (torusConstantNoiseTest L) ω : ℝ) := by
  have hL : 0 < L := Fact.out
  filter_upwards [hA, torusMollifiedNoise_integral_ae_eq_constantTest W hφ hM hMass ξ hξm hξ K hK hBound]
    with ω hAω hγ
  have hAmp : (∫ x, A ω x) = (g : ℂ) * ((L ^ 2 : ℝ) : ℂ) * (W.evaluate (torusConstantNoiseTest L) ω : ℝ) := by
    calc
      _ = ∫ x, ((g * ξ x ω : ℝ) : ℂ) := integral_congr_ae (.of_forall hAω)
      _ = _ := by
        rw [integral_complex_ofReal, integral_const_mul, hγ]
        push_cast
        ring
  rw [torusFirstParametrix_constantMode N hN m hm _ Q B hQ, hAmp]
  have hVolume : ((L ^ 4 : ℝ) : ℂ) * ((L⁻¹ ^ 4 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ hL.ne', one_pow, Complex.ofReal_one]
  calc
    _ = (((L ^ 4 : ℝ) : ℂ) * ((L⁻¹ ^ 4 : ℝ) : ℂ)) *
        (g * m⁻¹ ^ 2 * (L ^ 2 : ℝ) * (W.evaluate (torusConstantNoiseTest L) ω : ℝ)) := by ring
    _ = _ := by rw [hVolume, one_mul]

end PAM4D
