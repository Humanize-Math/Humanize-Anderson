import PAM4D.TaggedStochasticTerminalWard
import PAM4D.TorusParametrixTransfer

/-!
# Fourier test of the actual finite numerical resolvent

The operator matrix on physical Haar `L²` and the tagged terminal vertex
are evaluated on the same continuous noise sample.
-/

open MeasureTheory Polynomial
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

theorem torusFourierMonomial_eq_tagged (k : Grid 4) :
    torusFourierMonomial (L := L) k = taggedStochasticCharacter4 L (-k) := by
  ext x
  have h := torusFourierMonomial_sub (L := L) k 0 (-x)
  have hZero : torusFourierMonomial (L := L) k 0 = 1 := by
    simp only [torusFourierMonomial, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
      Finset.prod_const_one, ContinuousMap.one_apply]
  rw [zero_sub, neg_neg, hZero, one_mul] at h
  change torusFourierMonomial k x = _
  change torusFourierMonomial k x = taggedStochasticCharacter4 L k (-x) at h
  have hr := taggedStochasticCharacter4_reflection L (-k) x
  rw [neg_neg] at hr
  exact h.trans hr

theorem torusFreeResolvent_sandwich_kernelCoeff (m : ℂ) (hm : 0 < m.re)
    (J : PhysicalTorusOperator L) (k l : Grid 4) :
    let G := torusFreeResolvent m hm
    torusOperatorKernelCoeff (G * J * G) k l =
      (torusFreeResolventSymbol L m k * torusFreeResolventSymbol L m l) * torusOperatorKernelCoeff J k l := by
  intro G
  have h (A : PhysicalTorusOperator L) :
      torusOperatorKernelCoeff A k l = (torusOperatorFourierBasis L).repr (A (torusOperatorMode L l)) k := by
    rw [HilbertBasis.repr_apply_apply, torusOperatorFourierBasis_apply, torusOperatorKernelCoeff]
  rw [h, h, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    show G = torusFreeResolvent m hm from rfl, torusFreeResolvent_repr, torusFreeResolvent_mode]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Exact positive-degree numerical resolvent Fourier coefficient in
terms of the bare terminal vertex test. The two exterior Green factors
and the unit-normalized Haar basis are kept explicit. -/
theorem torusParametrix_terminalFourier (N j : ℕ) (hj : 0 < j) {u m : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m * u).re) (hm : 0 < m.re)
    (X : C(PAMTorus L, ℂ)) (g : ℂ) (Q : Finset ℕ) (B : ℕ → ℂ) (k l : Grid 4) :
    let K := angledConvolutionResolvent4 L hu huRe m hmu
    let V := finiteVertex N (uvBoundedPotential X (monomial 1 g) (∑ q ∈ Q, monomial (2 * q) (B q))) (C K)
    let U := torusPotentialPolynomial (torusMultiplication (g • X)) Q
      (fun q ↦ algebraMap ℂ (PhysicalTorusOperator L) (B q))
    torusOperatorKernelCoeff ((torusParametrixPolynomial N (torusFreeResolvent m hm) U).coeff j) k l =
      (torusFreeResolventSymbol L m k * torusFreeResolventSymbol L m l * ((L⁻¹ ^ 4 : ℝ) : ℂ)) *
      ∫ x, taggedStochasticCharacter4 L k x * V.coeff j (taggedStochasticCharacter4 L (-l)) x := by
  intro K V U
  let G := torusFreeResolvent (L := L) m hm
  let T := finiteVertex N U (C G)
  have hz : ((C G + C G * T * C G).coeff j) = G * T.coeff j * G := by
    simp only [coeff_add, coeff_C_mul, coeff_mul_C, coeff_C, if_neg hj.ne', zero_add]
  have hT (f : C(PAMTorus L, ℂ)) : torusContinuousToL2 (V.coeff j f) = T.coeff j (torusContinuousToL2 f) := by
    exact torusContinuousToL2_vertex_coefficient hu huRe hmu hm N j X g Q B f
  change torusOperatorKernelCoeff ((torusParametrixPolynomial N G U).coeff j) k l = _
  rw [torusParametrixPolynomial_eq, hz, torusFreeResolvent_sandwich_kernelCoeff,
    torusOperatorKernelCoeff_of_intertwines hT, ← mul_assoc]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    dsimp only
    rw [torusFourierMonomial_eq_tagged l, ← show (torusFourierMonomial (L := L) (-k)) x =
      conj (torusFourierMonomial k x) from congrArg (fun f : C(PAMTorus L, ℂ) ↦ f x) (torusFourierMonomial_neg k),
      torusFourierMonomial_eq_tagged, neg_neg]

set_option maxHeartbeats 800000 in
/-- The labelled terminal cumulant is the cumulant of actual numerical
resolvent matrix elements after restoring the Green multipliers and the
Haar volume factors. Distinct slots may have different masses, labels,
and left and right modes. -/
theorem torusParametrix_terminalFourier_cumulant {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (P : Measure Ω) (N : ℕ) (n : V → Fin (N + 1)) (hn : ∀ i, 0 < (n i : ℕ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    (hmu : ∀ i, 0 < (m i * u).re) (hm : ∀ i, 0 < (m i).re)
    (X : Ω → C(PAMTorus L, ℂ)) (g : V → ℂ) (Q : V → Finset ℕ) (B : V → ℕ → ℂ) (k l : V → Grid 4) :
    let U (i : V) (ω : Ω) := torusPotentialPolynomial (torusMultiplication (g i • X ω)) (Q i)
      (fun q ↦ algebraMap ℂ (PhysicalTorusOperator L) (B i q))
    let J (i : V) (ω : Ω) := (torusParametrixPolynomial (N + 1) (torusFreeResolvent (m i) (hm i)) (U i ω)).coeff (n i : ℕ)
    let c (i : V) := torusFreeResolventSymbol L (m i) (k i) * torusFreeResolventSymbol L (m i) (l i) *
      ((L⁻¹ ^ 4 : ℝ) : ℂ)
    uvOrderedCumulant P (fun i ω ↦ torusOperatorKernelCoeff (J i ω) (k i) (l i)) =
      (∏ i, c i) * taggedPhysicalStochasticTerminalSlot4 (P := P) L hu huRe m hmu
        (fun i ↦ monomial 1 (g i)) (fun i ↦ ∑ q ∈ Q i, monomial (2 * q) (B i q)) N n
        (fun i ↦ taggedStochasticCharacter4 L (-k i)) (fun i ↦ taggedStochasticCharacter4 L (-l i))
        (fun i ↦ taggedStochasticCharacter4_integrable L (-k i)) (fun _ ↦ 0) X := by
  intro U J c
  let W (i : V) (ω : Ω) := finiteVertex (N + 1)
    (uvBoundedPotential (X ω) (monomial 1 (g i)) (∑ q ∈ Q i, monomial (2 * q) (B i q)))
    (C (angledConvolutionResolvent4 L hu huRe (m i) (hmu i)))
  let Y (i : V) (ω : Ω) := ∫ x, taggedStochasticCharacter4 L (k i) x *
    (W i ω).coeff (n i : ℕ) (taggedStochasticCharacter4 L (-l i)) x
  have hFourier : (fun i ω ↦ torusOperatorKernelCoeff (J i ω) (k i) (l i)) = fun i ω ↦ c i * Y i ω := by
    funext i ω
    exact torusParametrix_terminalFourier (N + 1) (n i) (hn i) hu huRe (hmu i) (hm i)
      (X ω) (g i) (Q i) (B i) (k i) (l i)
  rw [hFourier, uvOrderedCumulant_mul_slots]
  congr 1
  unfold taggedPhysicalStochasticTerminalSlot4
  apply congrArg (uvOrderedCumulant P)
  funext i ω
  exact (taggedStochasticCharacter4_convolution_at_zero L (k i) _).symm

end PAM4D
