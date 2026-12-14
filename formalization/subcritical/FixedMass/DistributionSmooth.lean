import FixedMass.DistributionTorus
import PAM4D.TorusInitialDataSmooth
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Module

/-!
# Native periodic tests in the Fourier distribution presentation

For a smooth test in physical coordinates, the periodic integration by
parts formula gives coefficient decay of every polynomial order. Hence
the distribution evaluation defined by the Fourier sequence applies to
these native tests, and to their tensors.
-/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace

noncomputable section

namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The native torus Fourier coefficient with respect to the unit Haar
measure, in the convention of the physical operator Fourier basis. -/
def unitNativeFourierCoefficient (F : C(UnitTorus, ℂ)) (k : Grid 4) : ℂ :=
  ∫ x : UnitTorus, conj (torusOperatorModeFn 1 k x) * F x

private theorem unitModeFn_norm (k : Grid 4) (x : UnitTorus) :
    ‖torusOperatorModeFn 1 k x‖ = 1 := by
  simp [torusOperatorModeFn, norm_prod, Circle.norm_coe]

private theorem unitNativeFourierCoefficient_le (F : C(UnitTorus, ℂ)) (k : Grid 4) :
    ‖unitNativeFourierCoefficient F k‖ ≤ ‖F‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitTorus))
    (f := fun x ↦ conj (torusOperatorModeFn 1 k x) * F x)
    (.of_forall fun x ↦ by
      rw [norm_mul, Complex.norm_conj, unitModeFn_norm, one_mul]
      exact ContinuousMap.norm_coe_le_norm F x)
  simpa [unitNativeFourierCoefficient, Measure.real_def, torusVolume4] using h

private theorem unitTorusDerivative_fourier_bound (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (j : Fin 4) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Grid 4,
      |periodicFrequency 1 k j| ^ n * ‖unitNativeFourierCoefficient F k‖ ≤ B := by
  let J := smoothDirectionalJet (Pi.single j (1 : ℝ)) (fun x ↦ F (torusProjection4 1 x)) n
  have hJ : Continuous J := (smoothDirectionalJet_contDiff _ hF n).continuous
  obtain ⟨K, hCell⟩ := torusSmooth_compactCell (L := 1) zero_lt_one
  obtain ⟨D, hD⟩ := K.exists_bound_of_continuousOn hJ.continuousOn
  let μ := periodMeasure4 1
  letI : IsFiniteMeasure μ := periodMeasure4_finite zero_lt_one
  refine ⟨max D 0 * μ.real univ, by positivity, fun k ↦ ?_⟩
  have hBound : ∀ᵐ x ∂μ, ‖conj (torusOperatorModeFn 1 k (torusProjection4 1 x)) * J x‖ ≤
      max D 0 := hCell.mono fun x hx ↦ by
    rw [norm_mul, Complex.norm_conj, unitModeFn_norm, one_mul]
    exact (hD x hx).trans (le_max_left _ _)
  have h := norm_integral_le_of_norm_le_const hBound
  rw [show (∫ x, conj (torusOperatorModeFn 1 k (torusProjection4 1 x)) * J x ∂μ) =
    (Complex.I * (periodicFrequency 1 k j : ℂ)) ^ n * unitNativeFourierCoefficient F k
      from torusSmoothDirectionalJet_spatialCoefficient F hF k j n] at h
  simpa only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_eq_abs]
    using h

/-- An arbitrary polynomially weighted physical Fourier coefficient is
bounded by the zeroth order norm and finitely many directional derivatives
on the compact fundamental cell. -/
theorem unitNativeFourierCoefficient_rapidBound (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Grid 4,
      unitTorusModeWeight (k, false) ^ n * ‖unitNativeFourierCoefficient F k‖ ≤ C := by
  choose B hB hBound using fun j : Fin 4 ↦ unitTorusDerivative_fourier_bound F hF j (2 * n)
  refine ⟨5 ^ n * (‖F‖ + ∑ j : Fin 4, B j),
    mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ hB j)),
    fun k ↦ ?_⟩
  let ξ := periodicFrequency 1 k
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun i ↦ |ξ i|) Finset.univ_nonempty
  let r := max 1 |ξ j|
  have hr : 1 ≤ r := le_max_left _ _
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hWeight : unitTorusModeWeight (k, false) ≤ 5 * r ^ 2 := by
    have h₁ : 1 ≤ r ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hr 2
    have h₂ : (∑ i : Fin 4, ξ i ^ 2) ≤ 4 * r ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin 4, r ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [← sq_abs (ξ i)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hj i hi).trans (le_max_right _ _)) 2
        _ = _ := by simp
    change 1 + ∑ i : Fin 4, ξ i ^ 2 ≤ 5 * r ^ 2
    linarith
  have hR : r ^ (2 * n) * ‖unitNativeFourierCoefficient F k‖ ≤ ‖F‖ + ∑ j : Fin 4, B j := by
    dsimp only [r]
    rcases le_total |ξ j| 1 with h | h
    · rw [max_eq_left h, one_pow, one_mul]
      exact (unitNativeFourierCoefficient_le F k).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hB i))
    · rw [max_eq_right h]
      exact (hBound j k).trans ((Finset.single_le_sum (fun i _ ↦ hB i)
        (Finset.mem_univ j)).trans (le_add_of_nonneg_left (norm_nonneg _)))
  calc
    _ ≤ (5 * r ^ 2) ^ n * ‖unitNativeFourierCoefficient F k‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans (one_le_unitTorusModeWeight _)) hWeight _) (norm_nonneg _)
    _ = 5 ^ n * (r ^ (2 * n) * ‖unitNativeFourierCoefficient F k‖) := by
      rw [mul_pow, pow_mul r 2 n, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

/-- Real coefficients appearing in the Fourier expansion of a real
periodic test. The negative imaginary part accounts for the conjugation
in the Fourier coefficient and the sine mode. -/
def unitNativeRealFourierCoefficient (F : C(UnitTorus, ℂ)) (i : RealTorusMode) : ℝ :=
  if i.2 then -(unitNativeFourierCoefficient F i.1).im else (unitNativeFourierCoefficient F i.1).re

private theorem abs_unitNativeRealFourierCoefficient (F : C(UnitTorus, ℂ)) (i : RealTorusMode) :
    |unitNativeRealFourierCoefficient F i| ≤ ‖unitNativeFourierCoefficient F i.1‖ := by
  rcases i with ⟨k, b⟩
  cases b
  · exact Complex.abs_re_le_norm _
  · simpa only [unitNativeRealFourierCoefficient, if_true, abs_neg] using
      Complex.abs_im_le_norm (unitNativeFourierCoefficient F k)

theorem unitNativeRealFourierCoefficient_summable (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) (n : ℕ) :
    Summable (fun i ↦ unitTorusModeWeight i ^ n * |unitNativeRealFourierCoefficient F i|) := by
  obtain ⟨C, hC, hCoeff⟩ := unitNativeFourierCoefficient_rapidBound F hF (n + 4)
  have hS : Summable (fun i ↦ (unitTorusModeWeight i ^ 2)⁻¹ ^ 2) := by
    have h := ENNReal.summable_toReal unitTorusModeWeight_inverse_sum.ne
    exact h.congr fun i ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg
    (pow_nonneg (zero_le_one.trans (one_le_unitTorusModeWeight i)) _) (abs_nonneg _)) ?_
    (hS.mul_left C)
  intro i
  let w := unitTorusModeWeight i
  have hw : 0 < w := zero_lt_one.trans_le (one_le_unitTorusModeWeight i)
  have ha : w ^ (n + 4) * |unitNativeRealFourierCoefficient F i| ≤ C :=
    (mul_le_mul_of_nonneg_left (abs_unitNativeRealFourierCoefficient F i)
      (pow_nonneg hw.le _)).trans (hCoeff i.1)
  have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg ((w ^ 2)⁻¹))
  have hwEq : w ^ 4 * (w ^ 2)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, ← pow_mul]
    exact mul_inv_cancel₀ (pow_ne_zero _ hw.ne')
  change w ^ n * |unitNativeRealFourierCoefficient F i| ≤ C * (w ^ 2)⁻¹ ^ 2
  rw [pow_add] at hb
  calc
    _ = (w ^ n * w ^ 4 * |unitNativeRealFourierCoefficient F i|) * (w ^ 2)⁻¹ ^ 2 := by
      linear_combination -(w ^ n * |unitNativeRealFourierCoefficient F i|) * hwEq
    _ ≤ _ := hb

def unitNativeTest (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) :
    FourierDistribution.RapidTest unitTorusModeWeight :=
  ⟨unitNativeRealFourierCoefficient F, unitNativeRealFourierCoefficient_summable F hF⟩

def unitNativeTensorTest (F H : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (hH : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ H (torusProjection4 1 x))) :
    FourierDistribution.RapidTest unitTorusKernelWeight := by
  refine ⟨fun p ↦ unitNativeRealFourierCoefficient F p.1 * unitNativeRealFourierCoefficient H p.2,
    fun n ↦ ?_⟩
  have h₁ := unitNativeRealFourierCoefficient_summable F hF n
  have h₂ := unitNativeRealFourierCoefficient_summable H hH n
  exact (h₁.mul_of_nonneg h₂ (fun i ↦ mul_nonneg
    (pow_nonneg (zero_le_one.trans (one_le_unitTorusModeWeight i)) _) (abs_nonneg _))
    (fun i ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_unitTorusModeWeight i)) _)
      (abs_nonneg _))).congr
    (fun p ↦ by simp only [unitTorusKernelWeight, mul_pow, abs_mul]; ring)

theorem continuous_unitNativeTest_pair (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) :
    Continuous (fun w : UnitTorusDistribution ↦ w.pair (unitNativeTest F hF)) :=
  FourierDistribution.continuous_pair _

theorem continuous_unitNativeTensorTest_pair (F H : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (hH : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ H (torusProjection4 1 x))) :
    Continuous (fun w : UnitTorusKernelDistribution ↦ w.pair (unitNativeTensorTest F H hF hH)) :=
  FourierDistribution.continuous_pair _

/-- Identification of the literal integral coefficients with those of
the earlier Hilbert basis. -/
theorem unitNativeFourierCoefficient_eq_repr (F : C(UnitTorus, ℂ)) (k : Grid 4) :
    unitNativeFourierCoefficient F k = (torusOperatorFourierBasis 1).repr (torusInitialDataL2 F) k := by
  rw [torusSmoothBasis_repr]
  exact integral_congr_ae
    ((ContinuousMap.coeFn_toLp (𝕜 := ℂ) (volume : Measure UnitTorus) F).symm.mono
      fun _ hx ↦ congrArg (_ * ·) hx)

private theorem unitNativeFourierCoefficient_neg (F : C(UnitTorus, ℂ))
    (hReal : ∀ x, (F x).im = 0) (k : Grid 4) :
    unitNativeFourierCoefficient F (-k) = conj (unitNativeFourierCoefficient F k) := by
  unfold unitNativeFourierCoefficient
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  have hMode (l : Grid 4) : torusOperatorModeFn 1 l x = torusFourierMonomial (L := 1) l x := by
    simp [torusOperatorModeFn, torusFourierMonomial]
  rw [hMode, hMode, torusFourierMonomial_neg]
  change conj (conj (torusFourierMonomial (L := 1) k x)) * F x =
    conj (conj (torusFourierMonomial (L := 1) k x) * F x)
  rw [map_mul, Complex.conj_eq_iff_im.mpr (hReal x)]

private theorem unitNativeRealFourierGroup (F : C(UnitTorus, ℂ))
    (hReal : ∀ x, (F x).im = 0) (k : Grid 4) :
    (∑ b : Bool, (unitNativeRealFourierCoefficient F (k, b) : ℂ) •
        complexRealTorusMode (k, b)) =
      ((1 / 2 : ℝ) : ℂ) •
        (unitNativeFourierCoefficient F k • torusOperatorMode 1 k +
          unitNativeFourierCoefficient F (-k) • torusOperatorMode 1 (-k)) := by
  rw [Fintype.sum_bool, complexRealTorusMode_cos, complexRealTorusMode_sin,
    unitNativeFourierCoefficient_neg F hReal]
  let z := unitNativeFourierCoefficient F k
  change ((-z.im : ℝ) : ℂ) • ((((-(1 / 2) : ℝ) : ℂ) * Complex.I) •
      (torusOperatorMode 1 k - torusOperatorMode 1 (-k))) +
    (z.re : ℂ) • (((1 / 2 : ℝ) : ℂ) • (torusOperatorMode 1 k + torusOperatorMode 1 (-k))) =
    ((1 / 2 : ℝ) : ℂ) • (z • torusOperatorMode 1 k + conj z • torusOperatorMode 1 (-k))
  have hConj : (z.re : ℂ) - (z.im : ℂ) * Complex.I = conj z := by
    simpa only [Complex.conj_re, Complex.conj_im, Complex.ofReal_neg, neg_mul,
      ← sub_eq_add_neg] using Complex.re_add_im (conj z)
  calc
    _ = ((1 / 2 : ℝ) : ℂ) •
        (((z.re : ℂ) + (z.im : ℂ) * Complex.I) • torusOperatorMode 1 k +
         ((z.re : ℂ) - (z.im : ℂ) * Complex.I) • torusOperatorMode 1 (-k)) := by
      simp only [Complex.ofReal_neg]
      module
    _ = _ := by rw [Complex.re_add_im, hConj]

/-- The native smooth real function is the sum of its cosine and sine
terms in the actual unit Haar L² space. This uses completeness of the
old torus Hilbert basis and the absolute weighted coefficient bound. -/
theorem hasSum_unitNativeRealFourier (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (hReal : ∀ x, (F x).im = 0) :
    HasSum (fun i ↦ (unitNativeRealFourierCoefficient F i : ℂ) • complexRealTorusMode i)
      (torusInitialDataL2 F) := by
  have hsAbs : Summable (fun i ↦ |unitNativeRealFourierCoefficient F i|) := by
    simpa only [pow_zero, one_mul] using unitNativeRealFourierCoefficient_summable F hF 0
  let a (i : RealTorusMode) : UnitTorusL2 :=
    (unitNativeRealFourierCoefficient F i : ℂ) • complexRealTorusMode i
  have hs : Summable a := by
    refine Summable.of_norm_bounded _ hsAbs fun i ↦ ?_
    rw [show ‖a i‖ = |unitNativeRealFourierCoefficient F i| * ‖complexRealTorusMode i‖ by
      simp [a, norm_smul, Real.norm_eq_abs]]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact unitTorusLp_norm_le_of_bound zero_le_one
      ((complexRealTorusMode_coe i).mono fun x hx ↦ by
        rw [hx, Complex.norm_real, Real.norm_eq_abs]
        exact abs_realTorusModeFn i x)
  let f := torusInitialDataL2 F
  let d (k : Grid 4) := unitNativeFourierCoefficient F k • torusOperatorMode 1 k
  have hD : HasSum d f := by
    simpa only [d, f, unitNativeFourierCoefficient_eq_repr, torusOperatorFourierBasis_apply]
      using (torusOperatorFourierBasis 1).hasSum_repr f
  let en : Grid 4 ≃ Grid 4 :=
    { toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg }
  have hDn : HasSum (fun k : Grid 4 ↦ d (-k)) f := en.hasSum_iff.mpr hD
  have hGrouped : HasSum (fun k : Grid 4 ↦ ∑ b : Bool, a (k, b)) f := by
    have h := (hD.add hDn).const_smul ((1 / 2 : ℝ) : ℂ)
    have hx : ((1 / 2 : ℝ) : ℂ) • (f + f) = f := by module
    rw [hx] at h
    convert h using 1
    exact funext fun k ↦ unitNativeRealFourierGroup F hReal k
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod (f := a)]
  simpa only [tsum_fintype] using hGrouped.tsum_eq

private def unitNativeSymmetricPair (A : UnitTorusOperator) (f : UnitTorusL2) :
    UnitTorusL2 →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (Complex.reCLM.comp (((innerSL ℂ f).comp A).restrictScalars ℝ) +
    Complex.reCLM.comp ((innerSL ℂ (A f)).restrictScalars ℝ))

private theorem unitNativeSymmetricPair_apply (A : UnitTorusOperator) (f g : UnitTorusL2) :
    unitNativeSymmetricPair A f g =
      ((⟪f, A g⟫_ℂ).re + (⟪g, A f⟫_ℂ).re) / 2 := by
  change (2⁻¹ : ℝ) * ((⟪f, A g⟫_ℂ).re + (⟪A f, g⟫_ℂ).re) = _
  have hSym : (⟪A f, g⟫_ℂ).re = (⟪g, A f⟫_ℂ).re := by
    simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) g (A f))
  rw [hSym]
  ring

private theorem unitNativeSymmetricPair_comm (A : UnitTorusOperator) (f g : UnitTorusL2) :
    unitNativeSymmetricPair A f g = unitNativeSymmetricPair A g f := by
  rw [unitNativeSymmetricPair_apply, unitNativeSymmetricPair_apply, add_comm]

/-- Evaluating the Fourier distribution of a bounded operator on a native
smooth real tensor gives its symmetric real Haar L² pairing. -/
theorem unitTorusOperatorDistribution_pair_nativeTensor (A : UnitTorusOperator)
    (F H : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (hH : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ H (torusProjection4 1 x)))
    (hFReal : ∀ x, (F x).im = 0) (hHReal : ∀ x, (H x).im = 0) :
    (unitTorusOperatorDistribution A).1.pair (unitNativeTensorTest F H hF hH) =
      ((⟪torusInitialDataL2 F, A (torusInitialDataL2 H)⟫_ℂ).re +
       (⟪torusInitialDataL2 H, A (torusInitialDataL2 F)⟫_ℂ).re) / 2 := by
  let a := unitNativeRealFourierCoefficient F
  let b := unitNativeRealFourierCoefficient H
  let f := torusInitialDataL2 F
  let g := torusInitialDataL2 H
  let u := complexRealTorusMode
  let B := unitNativeSymmetricPair A
  have ha : HasSum (fun i ↦ a i • u i) f := by
    simpa only [a, u, f, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      using hasSum_unitNativeRealFourier F hF hFReal
  have hb : HasSum (fun j ↦ b j • u j) g := by
    simpa only [b, u, g, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      using hasSum_unitNativeRealFourier H hH hHReal
  let t (p : RealTorusMode × RealTorusMode) := B (u p.1) (u p.2) * (a p.1 * b p.2)
  have hx (p : RealTorusMode × RealTorusMode) :
      (unitTorusOperatorDistribution A).1.coeff p * (unitNativeTensorTest F H hF hH).1 p =
        t p := by
    simp only [t, B, u, a, b, unitNativeSymmetricPair_apply, unitTorusOperatorDistribution_coeff,
      unitTorusOperatorPair]
    rfl
  have hs : Summable t := ((unitTorusOperatorDistribution A).1.pair_summable
    (unitNativeTensorTest F H hF hH)).congr hx
  rw [← unitNativeSymmetricPair_apply, FourierDistribution.pair]
  change (∑' p, (unitTorusOperatorDistribution A).1.coeff p *
      (unitNativeTensorTest F H hF hH).1 p) = B f g
  simp_rw [hx]
  rw [hs.tsum_prod (f := t)]
  have hInner (i : RealTorusMode) : (∑' j, t (i, j)) = a i * B (u i) g := by
    have h := ((B (u i)).hasSum hb).mul_left (a i)
    exact (h.congr_fun fun j ↦ by
      simp only [map_smul, smul_eq_mul, t]
      ring).tsum_eq
  simp_rw [hInner]
  rw [unitNativeSymmetricPair_comm A f g]
  exact (((B g).hasSum ha).congr_fun fun i ↦ by
    simp only [map_smul, smul_eq_mul]
    rw [unitNativeSymmetricPair_comm A (u i) g]).tsum_eq

end FixedMass
