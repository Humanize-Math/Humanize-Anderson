import FixedMass.DistributionSynthesis
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier tests on the physical product torus

Compact bounds on directional derivatives of a joint smooth lift imply
decay of its Fourier coefficients in the two frequency variables.
-/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal

noncomputable section

namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem smoothDirectionalJet_affine {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E →L[ℝ] V) (b : V) (f : V → ℂ) (hf : ContDiff ℝ ∞ f) (d : E) (n : ℕ) :
    smoothDirectionalJet d (fun x ↦ f (A x + b)) n =
      fun x ↦ smoothDirectionalJet (A d) f n (A x + b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [smoothDirectionalJet, smoothDirectionalJet, ih]
    have hF := ((smoothDirectionalJet_contDiff (A d) hf n).differentiable (by simp)
      (A x + b)).hasFDerivAt
    have hA := (A.hasFDerivAt (x := x)).add_const b
    exact congrArg (fun D : E →L[ℝ] ℂ ↦ D d) (hF.comp x hA).fderiv

private abbrev ProductTorus := UnitTorus × UnitTorus

def unitProductLift (F : C(UnitTorus × UnitTorus, ℂ))
    (x : Coordinates 4 × Coordinates 4) : ℂ :=
  F (torusProjection4 1 x.1, torusProjection4 1 x.2)

private def unitNativeLeftSlice (F : C(ProductTorus, ℂ)) (y : UnitTorus) : C(UnitTorus, ℂ) :=
  ⟨fun x ↦ F (x, y), F.continuous.comp (continuous_id.prodMk continuous_const)⟩

private theorem unitNativeLeftSlice_contDiff (F : C(ProductTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) (y : UnitTorus) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ unitNativeLeftSlice F y (torusProjection4 1 x)) := by
  simpa only [unitProductLift, Function.comp_def, torusProjection4_representative]
    using hF.comp (contDiff_id.prodMk (contDiff_const (c := torusRepresentative4 1 y)))

private theorem unitOperatorMode_norm (k : Grid 4) (x : UnitTorus) :
    ‖torusOperatorModeFn 1 k x‖ = 1 := by
  simp [torusOperatorModeFn, norm_prod, Circle.norm_coe]

private theorem unitRepresentative_mem (y : UnitTorus) :
    torusRepresentative4 1 y ∈ Icc (0 : Coordinates 4) (fun _ ↦ 1) :=
  ⟨fun j ↦ ((AddCircle.measurableEquivIco 1 0 (y j)).property).1,
   fun j ↦ by simpa only [zero_add] using
     (((AddCircle.measurableEquivIco 1 0 (y j)).property).2).le⟩

private theorem unitNativeLeftSlice_coefficientBound (F : C(ProductTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) (j : Fin 4) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : UnitTorus) (k : Grid 4),
      |periodicFrequency 1 k j| ^ n * ‖unitNativeFourierCoefficient (unitNativeLeftSlice F y) k‖ ≤ B := by
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let J := smoothDirectionalJet (d, 0) (unitProductLift F) n
  have hJ : Continuous J := (smoothDirectionalJet_contDiff _ hF n).continuous
  obtain ⟨hK, hCell⟩ := torusSmooth_compactCell (L := 1) zero_lt_one
  obtain ⟨D, hD⟩ := (hK.prod hK).exists_bound_of_continuousOn hJ.continuousOn
  let μ := periodMeasure4 1
  letI : IsFiniteMeasure μ := periodMeasure4_finite zero_lt_one
  refine ⟨max D 0 * μ.real univ, by positivity, fun y k ↦ ?_⟩
  let y' := torusRepresentative4 1 y
  let Jy := smoothDirectionalJet d (fun x ↦ unitNativeLeftSlice F y (torusProjection4 1 x)) n
  have hJet (x : Coordinates 4) : Jy x = J (x, y') := by
    simpa only [Jy, J, y', unitProductLift, unitNativeLeftSlice, ContinuousMap.coe_mk,
      ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero,
      zero_add, torusProjection4_representative]
      using congrFun (smoothDirectionalJet_affine
        (ContinuousLinearMap.inl ℝ (Coordinates 4) (Coordinates 4)) ((0 : Coordinates 4), y')
        (unitProductLift F) hF d n) x
  have hBound : ∀ᵐ x ∂μ, ‖conj (torusOperatorModeFn 1 k (torusProjection4 1 x)) * Jy x‖ ≤ max D 0 :=
    hCell.mono fun x hx ↦ by
      rw [norm_mul, Complex.norm_conj, unitOperatorMode_norm, one_mul, hJet]
      exact (hD (x, y') ⟨hx, unitRepresentative_mem y⟩).trans (le_max_left _ _)
  have h := norm_integral_le_of_norm_le_const hBound
  rw [show (∫ x, conj (torusOperatorModeFn 1 k (torusProjection4 1 x)) * Jy x ∂μ) =
    (Complex.I * (periodicFrequency 1 k j : ℂ)) ^ n *
      unitNativeFourierCoefficient (unitNativeLeftSlice F y) k from
      torusSmoothDirectionalJet_spatialCoefficient (unitNativeLeftSlice F y)
        (unitNativeLeftSlice_contDiff F hF y) k j n] at h
  simpa only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_eq_abs]
    using h

/-- The literal Fourier integral on the physical product of Haar tori. -/
def unitNativeProductFourierCoefficient (F : C(UnitTorus × UnitTorus, ℂ))
    (k l : Grid 4) : ℂ :=
  ∫ p : UnitTorus × UnitTorus,
    conj (torusOperatorModeFn 1 k p.1) * conj (torusOperatorModeFn 1 l p.2) * F p

private theorem unitNativeProductFourierCoefficient_leftIntegral (F : C(ProductTorus, ℂ))
    (k l : Grid 4) : unitNativeProductFourierCoefficient F k l =
      ∫ y : UnitTorus, conj (torusOperatorModeFn 1 l y) *
        unitNativeFourierCoefficient (unitNativeLeftSlice F y) k := by
  let f (z : ProductTorus) := conj (torusOperatorModeFn 1 k z.1) *
    conj (torusOperatorModeFn 1 l z.2) * F z
  have hf : Continuous f :=
    (((Complex.continuous_conj.comp (torusSmoothMode_continuous k)).comp continuous_fst).mul
      ((Complex.continuous_conj.comp (torusSmoothMode_continuous l)).comp continuous_snd)).mul
      F.continuous
  change (∫ z, f z ∂(volume : Measure UnitTorus).prod volume) = _
  rw [integral_prod_symm f (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  unfold unitNativeFourierCoefficient
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change _ * _ * F (x, y) = _ * (_ * F (x, y))
  ring

private theorem unitNativeProductFourierCoefficient_leftBound (F : C(ProductTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) (j : Fin 4) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k l : Grid 4),
      |periodicFrequency 1 k j| ^ n * ‖unitNativeProductFourierCoefficient F k l‖ ≤ B := by
  obtain ⟨B, hB, hSlice⟩ := unitNativeLeftSlice_coefficientBound F hF j n
  refine ⟨B, hB, fun k l ↦ ?_⟩
  let s := |periodicFrequency 1 k j| ^ n
  have hs : 0 ≤ s := pow_nonneg (abs_nonneg _) _
  have hBound : ∀ᵐ y ∂(volume : Measure UnitTorus),
      ‖(s : ℂ) * (conj (torusOperatorModeFn 1 l y) *
        unitNativeFourierCoefficient (unitNativeLeftSlice F y) k)‖ ≤ B := by
    refine .of_forall fun y ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, unitOperatorMode_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs]
    exact hSlice y k
  have h := norm_integral_le_of_norm_le_const hBound
  rw [integral_const_mul, ← unitNativeProductFourierCoefficient_leftIntegral, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs] at h
  simpa [Measure.real_def, torusVolume4] using h

private def unitNativeProductSwap (F : C(ProductTorus, ℂ)) : C(ProductTorus, ℂ) :=
  ⟨F ∘ Prod.swap, F.continuous.comp continuous_swap⟩

private theorem unitNativeProductFourierCoefficient_swap
    (F : C(ProductTorus, ℂ)) (k l : Grid 4) :
    unitNativeProductFourierCoefficient (unitNativeProductSwap F) l k =
      unitNativeProductFourierCoefficient F k l := by
  unfold unitNativeProductFourierCoefficient
  simp_rw [Measure.volume_eq_prod]
  refine (integral_congr_ae (.of_forall fun p ↦ ?_)).trans
    (integral_prod_swap (μ := (volume : Measure UnitTorus)) (ν := volume)
      (fun p ↦ conj (torusOperatorModeFn 1 k p.1) * conj (torusOperatorModeFn 1 l p.2) * F p))
  change _ * _ * F p.swap = _ * _ * F p.swap
  exact congrArg (· * F p.swap) (mul_comm _ _)

private theorem unitNativeProductFourierCoefficient_rightBound (F : C(ProductTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) (j : Fin 4) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k l : Grid 4),
      |periodicFrequency 1 l j| ^ n * ‖unitNativeProductFourierCoefficient F k l‖ ≤ B := by
  have hSwap : ContDiff ℝ ∞ (unitProductLift (unitNativeProductSwap F)) :=
    hF.comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨B, hB, hCoeff⟩ := unitNativeProductFourierCoefficient_leftBound _ hSwap j n
  refine ⟨B, hB, fun k l ↦ ?_⟩
  simpa only [unitNativeProductFourierCoefficient_swap] using hCoeff l k

/-- Every polynomially weighted coefficient of a smooth function on the
physical product torus is bounded. -/
theorem unitNativeProductFourierCoefficient_rapidBound (F : C(UnitTorus × UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k l : Grid 4),
      unitTorusKernelWeight ((k, false), (l, false)) ^ n *
        ‖unitNativeProductFourierCoefficient F k l‖ ≤ B := by
  choose C hC hLeft using fun j : Fin 4 ↦
    unitNativeProductFourierCoefficient_leftBound F hF j (4 * n)
  choose D hD hRight using fun j : Fin 4 ↦
    unitNativeProductFourierCoefficient_rightBound F hF j (4 * n)
  obtain ⟨E, hE, hZero⟩ := unitNativeProductFourierCoefficient_leftBound F hF 0 0
  let M := E + (∑ j, C j) + ∑ j, D j
  have hM : 0 ≤ M := add_nonneg (add_nonneg hE (Finset.sum_nonneg fun j _ ↦ hC j))
    (Finset.sum_nonneg fun j _ ↦ hD j)
  refine ⟨25 ^ n * M, mul_nonneg (by positivity) hM, fun k l ↦ ?_⟩
  let f (p : Bool × Fin 4) := periodicFrequency 1 (if p.1 then l else k) p.2
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Bool × Fin 4))
    (fun p ↦ |f p|) Finset.univ_nonempty
  let r := max 1 |f i|
  have hr : 1 ≤ r := le_max_left _ _
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hf (p : Bool × Fin 4) : |f p| ≤ r :=
    (hi p (Finset.mem_univ _)).trans (le_max_right _ _)
  have hWeight (a : Grid 4) (ha : ∀ j, |periodicFrequency 1 a j| ≤ r) :
      unitTorusModeWeight (a, false) ≤ 5 * r ^ 2 := by
    have h₁ : 1 ≤ r ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hr 2
    have h₂ : (∑ j : Fin 4, periodicFrequency 1 a j ^ 2) ≤ 4 * r ^ 2 := by
      calc
        _ ≤ ∑ _j : Fin 4, r ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          rw [← sq_abs (periodicFrequency 1 a j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
        _ = _ := by simp
    change 1 + ∑ j : Fin 4, periodicFrequency 1 a j ^ 2 ≤ 5 * r ^ 2
    linarith
  have hW : unitTorusKernelWeight ((k, false), (l, false)) ≤ 25 * r ^ 4 := by
    calc
      _ ≤ (5 * r ^ 2) * (5 * r ^ 2) :=
        mul_le_mul (hWeight k fun j ↦ hf (false, j)) (hWeight l fun j ↦ hf (true, j))
          (zero_le_one.trans (one_le_unitTorusModeWeight _)) (by positivity)
      _ = _ := by ring
  have hR : r ^ (4 * n) * ‖unitNativeProductFourierCoefficient F k l‖ ≤ M := by
    dsimp only [r]
    rcases le_total |f i| 1 with h | h
    · rw [max_eq_left h, one_pow, one_mul]
      have hZ : ‖unitNativeProductFourierCoefficient F k l‖ ≤ E := by
        simpa only [pow_zero, one_mul] using hZero k l
      exact hZ.trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hC j)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hD j)))
    · rw [max_eq_right h]
      rcases i with ⟨b, j⟩
      cases b
      · exact (hLeft j k l).trans ((Finset.single_le_sum (fun i _ ↦ hC i)
          (Finset.mem_univ j)).trans ((le_add_of_nonneg_left hE).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hD i))))
      · exact (hRight j k l).trans ((Finset.single_le_sum (fun i _ ↦ hD i)
          (Finset.mem_univ j)).trans (le_add_of_nonneg_left
            (add_nonneg hE (Finset.sum_nonneg fun i _ ↦ hC i))))
  calc
    _ ≤ (25 * r ^ 4) ^ n * ‖unitNativeProductFourierCoefficient F k l‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans (one_le_unitTorusKernelWeight _)) hW _) (norm_nonneg _)
    _ = 25 ^ n * (r ^ (4 * n) * ‖unitNativeProductFourierCoefficient F k l‖) := by
      rw [mul_pow, pow_mul r 4 n, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

private def unitRealModeFactor (b : Bool) : ℂ :=
  if b then Complex.I / 2 else 1 / 2

private def unitRealModeSign (b : Bool) : ℂ :=
  if b then -1 else 1

private theorem unitRealModeFactor_norm (b : Bool) : ‖unitRealModeFactor b‖ = 1 / 2 := by
  cases b <;> simp [unitRealModeFactor, norm_div]

private theorem unitRealModeSign_norm (b : Bool) : ‖unitRealModeSign b‖ = 1 := by
  cases b <;> simp [unitRealModeSign]

private theorem unitRealTorusModeFn_conjMode (i : RealTorusMode) (x : UnitTorus) :
    (realTorusModeFn i x : ℂ) = unitRealModeFactor i.2 *
      (conj (torusOperatorModeFn 1 i.1 x) +
        unitRealModeSign i.2 * conj (torusOperatorModeFn 1 (-i.1) x)) := by
  rcases i with ⟨k, b⟩
  have hMode (l : Grid 4) : torusOperatorModeFn 1 l x = torusFourierMonomial (L := 1) l x := by
    simp [torusOperatorModeFn, torusFourierMonomial]
  rw [hMode, hMode, torusFourierMonomial_neg]
  cases b <;> apply Complex.ext <;>
    simp [realTorusModeFn, unitRealModeFactor, unitRealModeSign, div_eq_mul_inv, Complex.mul_re,
      Complex.mul_im] <;> ring

private def unitNativeProductRealIntegral (F : C(ProductTorus, ℂ))
    (p : RealTorusMode × RealTorusMode) : ℂ :=
  ∫ x : ProductTorus, (realTorusModeFn p.1 x.1 : ℂ) * (realTorusModeFn p.2 x.2 : ℂ) * F x

private theorem unitNativeProductRealIntegral_eq (F : C(ProductTorus, ℂ))
    (k l : Grid 4) (b c : Bool) :
    unitNativeProductRealIntegral F ((k, b), (l, c)) =
      (unitRealModeFactor b * unitRealModeFactor c) *
        (unitNativeProductFourierCoefficient F k l +
         unitRealModeSign b * unitNativeProductFourierCoefficient F (-k) l +
         unitRealModeSign c * unitNativeProductFourierCoefficient F k (-l) +
         (unitRealModeSign b * unitRealModeSign c) * unitNativeProductFourierCoefficient F (-k) (-l)) := by
  let g (a d : Grid 4) (x : ProductTorus) := conj (torusOperatorModeFn 1 a x.1) *
    conj (torusOperatorModeFn 1 d x.2) * F x
  have hInt (a d : Grid 4) : Integrable (g a d) := by
    have hC : Continuous (g a d) :=
      (((Complex.continuous_conj.comp (torusSmoothMode_continuous a)).comp continuous_fst).mul
        ((Complex.continuous_conj.comp (torusSmoothMode_continuous d)).comp continuous_snd)).mul
        F.continuous
    exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B := unitRealModeSign b
  let C := unitRealModeSign c
  let M := unitRealModeFactor b * unitRealModeFactor c
  change (∫ x : ProductTorus, (realTorusModeFn (k, b) x.1 : ℂ) *
      (realTorusModeFn (l, c) x.2 : ℂ) * F x) =
    M * ((∫ x, g k l x) + B * (∫ x, g (-k) l x) + C * (∫ x, g k (-l) x) +
      (B * C) * (∫ x, g (-k) (-l) x))
  calc
    _ = ∫ x : ProductTorus, M * (g k l x + B * g (-k) l x + C * g k (-l) x +
          (B * C) * g (-k) (-l) x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [unitRealTorusModeFn_conjMode, unitRealTorusModeFn_conjMode]
      dsimp only [M, B, C, g]
      ring
    _ = _ := by
      rw [integral_const_mul]
      erw [integral_add
        (((hInt k l).add ((hInt (-k) l).const_mul B)).add ((hInt k (-l)).const_mul C))
        ((hInt (-k) (-l)).const_mul (B * C)),
        integral_add ((hInt k l).add ((hInt (-k) l).const_mul B)) ((hInt k (-l)).const_mul C),
        integral_add (hInt k l) ((hInt (-k) l).const_mul B)]
      simp only [integral_const_mul]

/-- Real coordinates of a native product test are its Haar integrals
against the real tensor Fourier modes. -/
def unitNativeProductRealFourierCoefficient (F : C(UnitTorus × UnitTorus, ℂ))
    (p : RealTorusMode × RealTorusMode) : ℝ :=
  (unitNativeProductRealIntegral F p).re

private theorem unitTorusModeWeight_neg (k : Grid 4) (b : Bool) :
    unitTorusModeWeight (-k, b) = unitTorusModeWeight (k, b) := by
  unfold unitTorusModeWeight bracketSq
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [periodicFrequency, gridPoint, mul_neg]

theorem unitNativeProductRealFourierCoefficient_rapidBound (F : C(UnitTorus × UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : RealTorusMode × RealTorusMode,
      unitTorusKernelWeight p ^ n * |unitNativeProductRealFourierCoefficient F p| ≤ B := by
  obtain ⟨B, hB, hCorr⟩ := unitNativeProductFourierCoefficient_rapidBound F hF n
  refine ⟨B, hB, ?_⟩
  rintro ⟨⟨k, b⟩, ⟨l, c⟩⟩
  let w := unitTorusKernelWeight ((k, b), (l, c)) ^ n
  have hw : 0 < w := pow_pos (zero_lt_one.trans_le (one_le_unitTorusKernelWeight _)) _
  have h₁ : ‖unitNativeProductFourierCoefficient F k l‖ ≤ B / w :=
    (le_div_iff₀ hw).2 (by rw [mul_comm]; exact hCorr k l)
  have h₂ : ‖unitNativeProductFourierCoefficient F (-k) l‖ ≤ B / w :=
    (le_div_iff₀ hw).2 (by rw [mul_comm]; simpa only [unitTorusKernelWeight,
      unitTorusModeWeight_neg] using hCorr (-k) l)
  have h₃ : ‖unitNativeProductFourierCoefficient F k (-l)‖ ≤ B / w :=
    (le_div_iff₀ hw).2 (by rw [mul_comm]; simpa only [unitTorusKernelWeight,
      unitTorusModeWeight_neg] using hCorr k (-l))
  have h₄ : ‖unitNativeProductFourierCoefficient F (-k) (-l)‖ ≤ B / w :=
    (le_div_iff₀ hw).2 (by rw [mul_comm]; simpa only [unitTorusKernelWeight,
      unitTorusModeWeight_neg] using hCorr (-k) (-l))
  change w * |(unitNativeProductRealIntegral F ((k, b), (l, c))).re| ≤ B
  rw [mul_comm]
  apply (le_div_iff₀ hw).1
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [unitNativeProductRealIntegral_eq, norm_mul, norm_mul, unitRealModeFactor_norm, unitRealModeFactor_norm]
  refine (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num)).trans_eq
    (show (1 / 2 : ℝ) * (1 / 2 : ℝ) * (4 * (B / w)) = B / w by ring)
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, unitRealModeSign_norm, unitRealModeSign_norm, one_mul, one_mul]
  have hAdd₁ := (norm_add_le (unitNativeProductFourierCoefficient F k l)
      (unitRealModeSign b * unitNativeProductFourierCoefficient F (-k) l))
  rw [norm_mul, unitRealModeSign_norm, one_mul] at hAdd₁
  have hAdd₂ := (norm_add_le (unitNativeProductFourierCoefficient F k l +
      unitRealModeSign b * unitNativeProductFourierCoefficient F (-k) l)
      (unitRealModeSign c * unitNativeProductFourierCoefficient F k (-l)))
  rw [norm_mul, unitRealModeSign_norm, one_mul] at hAdd₂
  linarith

theorem unitNativeProductRealFourierCoefficient_summable (F : C(UnitTorus × UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) (n : ℕ) :
    Summable (fun p ↦ unitTorusKernelWeight p ^ n * |unitNativeProductRealFourierCoefficient F p|) := by
  obtain ⟨B, _, hB⟩ := unitNativeProductRealFourierCoefficient_rapidBound F hF (n + 4)
  have hS : Summable (fun p ↦ (unitTorusKernelWeight p ^ 2)⁻¹ ^ 2) := by
    exact (ENNReal.summable_toReal unitTorusKernelWeight_inverse_sum.ne).congr
      (fun p ↦ ENNReal.toReal_ofReal (sq_nonneg _))
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg
    (pow_nonneg (zero_le_one.trans (one_le_unitTorusKernelWeight p)) _) (abs_nonneg _)) ?_
    (hS.mul_left B)
  intro p
  let w := unitTorusKernelWeight p
  have hw : 0 < w := zero_lt_one.trans_le (one_le_unitTorusKernelWeight p)
  have hb := mul_le_mul_of_nonneg_right (hB p) (sq_nonneg ((w ^ 2)⁻¹))
  have hCancel : w ^ 4 * (w ^ 2)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, ← pow_mul]
    exact mul_inv_cancel₀ (pow_ne_zero _ hw.ne')
  change w ^ n * |unitNativeProductRealFourierCoefficient F p| ≤ B * (w ^ 2)⁻¹ ^ 2
  change (w ^ (n + 4) * |unitNativeProductRealFourierCoefficient F p|) * (w ^ 2)⁻¹ ^ 2 ≤ _ at hb
  rw [pow_add] at hb
  calc
    _ = (w ^ n * w ^ 4 * |unitNativeProductRealFourierCoefficient F p|) * (w ^ 2)⁻¹ ^ 2 := by
      linear_combination -(w ^ n * |unitNativeProductRealFourierCoefficient F p|) * hCancel
    _ ≤ _ := hb

def unitNativeProductTest (F : C(UnitTorus × UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) : FourierDistribution.RapidTest unitTorusKernelWeight :=
  ⟨unitNativeProductRealFourierCoefficient F, unitNativeProductRealFourierCoefficient_summable F hF⟩

theorem continuous_unitNativeProductTest_pair (F : C(UnitTorus × UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) :
    Continuous (fun w : UnitTorusKernelDistribution ↦ w.pair (unitNativeProductTest F hF)) :=
  FourierDistribution.continuous_pair _

private def unitNativeRealIntegral (F : C(UnitTorus, ℂ)) (i : RealTorusMode) : ℂ :=
  ∫ x : UnitTorus, (realTorusModeFn i x : ℂ) * F x

private theorem integrable_unitNativeRealIntegrand (F : C(UnitTorus, ℂ)) (i : RealTorusMode) :
    Integrable (fun x : UnitTorus ↦ (realTorusModeFn i x : ℂ) * F x) :=
  Continuous.integrable_of_hasCompactSupport
    ((Complex.continuous_ofReal.comp (continuous_realTorusModeFn i)).mul F.continuous)
    (HasCompactSupport.of_compactSpace _)

private theorem unitIntegral_re {f : UnitTorus → ℂ} (h : Integrable f) :
    (∫ x, (f x).re) = (∫ x, f x).re := integral_re h

private theorem unitIntegral_im {f : UnitTorus → ℂ} (h : Integrable f) :
    (∫ x, (f x).im) = (∫ x, f x).im := integral_im h

private theorem unitNativeRealIntegral_im (F : C(UnitTorus, ℂ)) (i : RealTorusMode)
    (hF : ∀ x, (F x).im = 0) : (unitNativeRealIntegral F i).im = 0 := by
  rw [unitNativeRealIntegral, ← unitIntegral_im (integrable_unitNativeRealIntegrand F i)]
  have h : (fun x : UnitTorus ↦ ((realTorusModeFn i x : ℂ) * F x).im) = 0 := by
    funext x
    simp [Complex.mul_im, hF]
  rw [h]
  change (∫ _ : UnitTorus, (0 : ℝ)) = 0
  simp

private theorem unitNativeRealIntegral_re (F : C(UnitTorus, ℂ)) (i : RealTorusMode)
    (hF : ∀ x, (F x).im = 0) :
    (unitNativeRealIntegral F i).re = unitNativeRealFourierCoefficient F i := by
  obtain ⟨k, b⟩ := i
  have hInt : Integrable (fun x : UnitTorus ↦ conj (torusOperatorModeFn 1 k x) * F x) :=
    Continuous.integrable_of_hasCompactSupport
      ((Complex.continuous_conj.comp (torusSmoothMode_continuous k)).mul F.continuous)
      (HasCompactSupport.of_compactSpace _)
  have hMode (x : UnitTorus) :
      torusOperatorModeFn 1 k x = torusFourierMonomial (L := 1) k x := by
    simp [torusOperatorModeFn, torusFourierMonomial]
  rw [unitNativeRealIntegral, ← unitIntegral_re (integrable_unitNativeRealIntegrand F (k, b))]
  cases b
  · change _ = (∫ x : UnitTorus, conj (torusOperatorModeFn 1 k x) * F x).re
    rw [← unitIntegral_re hInt]
    apply integral_congr_ae
    filter_upwards with x
    simp [hMode, realTorusModeFn, Complex.mul_re, hF]
  · change _ = -(∫ x : UnitTorus, conj (torusOperatorModeFn 1 k x) * F x).im
    rw [← unitIntegral_im hInt, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    simp [hMode, realTorusModeFn, Complex.mul_re, Complex.mul_im, hF]

/-- The native product of two torus test functions. -/
def unitNativeTensor (F H : C(UnitTorus, ℂ)) : C(UnitTorus × UnitTorus, ℂ) :=
  ⟨fun p ↦ F p.1 * H p.2, (F.continuous.comp continuous_fst).mul
    (H.continuous.comp continuous_snd)⟩

theorem contDiff_unitNativeTensor (F H : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (hH : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ H (torusProjection4 1 x))) :
    ContDiff ℝ ∞ (unitProductLift (unitNativeTensor F H)) :=
  (hF.comp contDiff_fst).mul (hH.comp contDiff_snd)

theorem unitNativeProductRealFourierCoefficient_tensor (F H : C(UnitTorus, ℂ))
    (hF : ∀ x, (F x).im = 0) (hH : ∀ x, (H x).im = 0)
    (p : RealTorusMode × RealTorusMode) :
    unitNativeProductRealFourierCoefficient (unitNativeTensor F H) p =
      unitNativeRealFourierCoefficient F p.1 * unitNativeRealFourierCoefficient H p.2 := by
  have h : unitNativeProductRealIntegral (unitNativeTensor F H) p =
      unitNativeRealIntegral F p.1 * unitNativeRealIntegral H p.2 := by
    calc
      _ = ∫ x : ProductTorus, ((realTorusModeFn p.1 x.1 : ℂ) * F x.1) *
            ((realTorusModeFn p.2 x.2 : ℂ) * H x.2) := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [unitNativeTensor, ContinuousMap.coe_mk]
        ring
      _ = _ := integral_prod_mul (μ := (volume : Measure UnitTorus)) (ν := volume)
        (fun x ↦ (realTorusModeFn p.1 x : ℂ) * F x)
        (fun y ↦ (realTorusModeFn p.2 y : ℂ) * H y)
  rw [unitNativeProductRealFourierCoefficient, h, Complex.mul_re, unitNativeRealIntegral_im F _ hF,
    zero_mul, sub_zero, unitNativeRealIntegral_re F _ hF, unitNativeRealIntegral_re H _ hH]

theorem unitNativeProductTest_tensor (F H : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (hH : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ H (torusProjection4 1 x)))
    (hFReal : ∀ x, (F x).im = 0) (hHReal : ∀ x, (H x).im = 0) :
    unitNativeProductTest (unitNativeTensor F H) (contDiff_unitNativeTensor F H hF hH) =
      unitNativeTensorTest F H hF hH := by
  apply Subtype.ext
  funext p
  exact unitNativeProductRealFourierCoefficient_tensor F H hFReal hHReal p

private def unitProductTorusSplit :
    UnitAddTorus (Fin 4 ⊕ Fin 4) ≃ₜ ProductTorus :=
  Homeomorph.sumPiEquivProdPi (Fin 4) (Fin 4) (fun _ ↦ AddCircle (1 : ℝ))

private def unitProductFourierIndex :
    (Fin 4 ⊕ Fin 4 → ℤ) ≃ Grid 4 × Grid 4 :=
  Equiv.sumPiEquivProdPi (fun _ ↦ ℤ)

private theorem unitProductMode_split (p : Fin 4 ⊕ Fin 4 → ℤ)
    (x : UnitAddTorus (Fin 4 ⊕ Fin 4)) :
    UnitAddTorus.mFourier p x =
      torusOperatorModeFn 1 (unitProductFourierIndex p).1 (unitProductTorusSplit x).1 *
      torusOperatorModeFn 1 (unitProductFourierIndex p).2 (unitProductTorusSplit x).2 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fintype.prod_sum_type]
  simp [torusOperatorModeFn, unitProductFourierIndex, unitProductTorusSplit,
    Homeomorph.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

private def unitProductFourierPullback (F : C(ProductTorus, ℂ)) :
    C(UnitAddTorus (Fin 4 ⊕ Fin 4), ℂ) :=
  ⟨F ∘ unitProductTorusSplit, F.continuous.comp unitProductTorusSplit.continuous⟩

private theorem unitProductFourierPullback_coefficient (F : C(ProductTorus, ℂ))
    (p : Fin 4 ⊕ Fin 4 → ℤ) :
    UnitAddTorus.mFourierCoeff (unitProductFourierPullback F) p =
      unitNativeProductFourierCoefficient F (unitProductFourierIndex p).1
        (unitProductFourierIndex p).2 := by
  let g (x : ProductTorus) := conj (torusOperatorModeFn 1 (unitProductFourierIndex p).1 x.1) *
    conj (torusOperatorModeFn 1 (unitProductFourierIndex p).2 x.2) * F x
  calc
    _ = ∫ x, g (unitProductTorusSplit x) := by
      rw [UnitAddTorus.mFourierCoeff]
      change (∫ x : UnitAddTorus (Fin 4 ⊕ Fin 4),
        UnitAddTorus.mFourier (-p) x • unitProductFourierPullback F x
        ∂Measure.pi (fun _ : Fin 4 ⊕ Fin 4 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))) = _
      rw [← unitTorus_volume_eq_productHaar (Fin 4 ⊕ Fin 4)]
      apply integral_congr_ae
      filter_upwards with x
      rw [UnitAddTorus.mFourier_neg, unitProductMode_split, map_mul, smul_eq_mul]
      rfl
    _ = _ := (volume_measurePreserving_sumPiEquivProdPi
      (fun _ : Fin 4 ⊕ Fin 4 ↦ AddCircle (1 : ℝ))).integral_comp
        (MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin 4 ⊕ Fin 4 ↦ AddCircle (1 : ℝ))).measurableEmbedding g

private theorem unitNativeProductFourierCoefficient_summable (F : C(ProductTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) :
    Summable (fun p : Grid 4 × Grid 4 ↦ unitNativeProductFourierCoefficient F p.1 p.2) := by
  let e (p : Grid 4 × Grid 4) : RealTorusMode × RealTorusMode := ((p.1, false), (p.2, false))
  have he : Injective e := fun _ _ h ↦ Prod.ext
    (congrArg (fun p : RealTorusMode × RealTorusMode ↦ p.1.1) h)
    (congrArg (fun p : RealTorusMode × RealTorusMode ↦ p.2.1) h)
  have hS : Summable (fun p ↦ (unitTorusKernelWeight p ^ 2)⁻¹ ^ 2) :=
    (ENNReal.summable_toReal unitTorusKernelWeight_inverse_sum.ne).congr
      (fun p ↦ ENNReal.toReal_ofReal (sq_nonneg _))
  obtain ⟨B, _, hB⟩ := unitNativeProductFourierCoefficient_rapidBound F hF 4
  refine Summable.of_norm_bounded _ ((hS.comp_injective he).mul_left B) fun p ↦ ?_
  change ‖unitNativeProductFourierCoefficient F p.1 p.2‖ ≤
    B * ((unitTorusKernelWeight (e p) ^ 2)⁻¹ ^ 2)
  rw [inv_pow, ← pow_mul, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (one_le_unitTorusKernelWeight _)) _)).2
    (by rw [mul_comm]; exact hB p.1 p.2)

/-- The literal native product Fourier coefficients recover the continuous
function pointwise through the absolutely summable complex Fourier series. -/
theorem hasSum_unitNativeProductFourier (F : C(UnitTorus × UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (unitProductLift F)) (x : UnitTorus × UnitTorus) :
    HasSum (fun p : Grid 4 × Grid 4 ↦ unitNativeProductFourierCoefficient F p.1 p.2 *
      (torusOperatorModeFn 1 p.1 x.1 * torusOperatorModeFn 1 p.2 x.2)) (F x) := by
  let G := unitProductFourierPullback F
  have hs : Summable (UnitAddTorus.mFourierCoeff G) := by
    refine ((unitNativeProductFourierCoefficient_summable F hF).comp_injective
      unitProductFourierIndex.injective).congr fun p ↦ ?_
    exact (unitProductFourierPullback_coefficient F p).symm
  have h := unitProductFourierIndex.symm.hasSum_iff.mpr
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs (unitProductTorusSplit.symm x))
  have hv : G (unitProductTorusSplit.symm x) = F x := by
    change F (unitProductTorusSplit (unitProductTorusSplit.symm x)) = F x
    rw [Homeomorph.apply_symm_apply]
  rw [hv] at h
  refine h.congr_fun fun p ↦ ?_
  change _ = UnitAddTorus.mFourierCoeff (unitProductFourierPullback F)
    (unitProductFourierIndex.symm p) •
      UnitAddTorus.mFourier (unitProductFourierIndex.symm p) (unitProductTorusSplit.symm x)
  rw [unitProductFourierPullback_coefficient, unitProductMode_split, smul_eq_mul,
    Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]

private theorem ofReal_unitNativeProductRealFourierCoefficient
    (F : C(ProductTorus, ℂ)) (hReal : ∀ x, (F x).im = 0)
    (p : RealTorusMode × RealTorusMode) :
    (unitNativeProductRealFourierCoefficient F p : ℂ) = unitNativeProductRealIntegral F p := by
  let g (x : ProductTorus) := (realTorusModeFn p.1 x.1 : ℂ) * (realTorusModeFn p.2 x.2 : ℂ) * F x
  have hg : Continuous g :=
    (((Complex.continuous_ofReal.comp (continuous_realTorusModeFn p.1)).comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp (continuous_realTorusModeFn p.2)).comp continuous_snd)).mul
      F.continuous
  have hi : Integrable g (volume : Measure ProductTorus) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : (∫ x, g x).im = ∫ x, (g x).im := (integral_im hi).symm
  have hImag : (unitNativeProductRealIntegral F p).im = 0 := by
    change (∫ x, g x).im = 0
    rw [h]
    have hZero : (fun x ↦ (g x).im) = (fun _ ↦ 0) := by
      funext x
      simp [g, Complex.mul_im, hReal]
    rw [hZero, integral_zero]
  simpa only [unitNativeProductRealFourierCoefficient, hImag, Complex.ofReal_zero,
    zero_mul, add_zero] using Complex.re_add_im (unitNativeProductRealIntegral F p)

private theorem tensor_mode_group (a b c d u v s t : ℂ) :
    (∑ e : Bool, ∑ f : Bool,
        ((unitRealModeFactor e * unitRealModeFactor f) *
          (a + unitRealModeSign e * b + unitRealModeSign f * c +
            unitRealModeSign e * unitRealModeSign f * d)) *
          ((unitRealModeFactor e * (u + unitRealModeSign e * v)) *
           (unitRealModeFactor f * (s + unitRealModeSign f * t)))) =
      (1 / 4 : ℂ) * (a * v * t + b * u * t + c * v * s + d * u * s) := by
  simp only [Fintype.sum_bool, unitRealModeFactor, unitRealModeSign, if_true, if_false,
    Bool.false_eq_true]
  have hI : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    ring
  ring_nf
  simp only [Complex.I_sq, hI]
  ring

private theorem unitTorusConjMode_neg (k : Grid 4) (x : UnitTorus) :
    conj (torusOperatorModeFn 1 (-k) x) = torusOperatorModeFn 1 k x := by
  have hMode (l : Grid 4) : torusOperatorModeFn 1 l x = torusFourierMonomial (L := 1) l x := by
    simp [torusOperatorModeFn, torusFourierMonomial]
  rw [hMode, hMode, torusFourierMonomial_neg]
  simp

private theorem unitNativeProductRealFourierGroup (F : C(ProductTorus, ℂ))
    (hReal : ∀ x, (F x).im = 0) (k l : Grid 4) (x : ProductTorus) :
    (∑ e : Bool, ∑ f : Bool, (unitNativeProductRealFourierCoefficient F ((k, e), (l, f)) : ℂ) *
        ((realTorusModeFn (k, e) x.1 : ℂ) * (realTorusModeFn (l, f) x.2 : ℂ))) =
      (1 / 4 : ℂ) *
        (unitNativeProductFourierCoefficient F k l * torusOperatorModeFn 1 k x.1 * torusOperatorModeFn 1 l x.2 +
         unitNativeProductFourierCoefficient F (-k) l * torusOperatorModeFn 1 (-k) x.1 * torusOperatorModeFn 1 l x.2 +
         unitNativeProductFourierCoefficient F k (-l) * torusOperatorModeFn 1 k x.1 * torusOperatorModeFn 1 (-l) x.2 +
         unitNativeProductFourierCoefficient F (-k) (-l) * torusOperatorModeFn 1 (-k) x.1 *
           torusOperatorModeFn 1 (-l) x.2) := by
  simp_rw [ofReal_unitNativeProductRealFourierCoefficient F hReal, unitNativeProductRealIntegral_eq,
    unitRealTorusModeFn_conjMode]
  have hMode (a : Grid 4) (z : UnitTorus) :
      conj (torusOperatorModeFn 1 a z) = torusOperatorModeFn 1 (-a) z := by
    have h := unitTorusConjMode_neg (-a) z
    simpa only [neg_neg] using h
  simpa only [unitTorusConjMode_neg, hMode k, hMode l] using tensor_mode_group
    (unitNativeProductFourierCoefficient F k l) (unitNativeProductFourierCoefficient F (-k) l)
    (unitNativeProductFourierCoefficient F k (-l)) (unitNativeProductFourierCoefficient F (-k) (-l))
    (conj (torusOperatorModeFn 1 k x.1)) (conj (torusOperatorModeFn 1 (-k) x.1))
    (conj (torusOperatorModeFn 1 l x.2)) (conj (torusOperatorModeFn 1 (-l) x.2))

set_option maxHeartbeats 800000 in
/-- The native real tensor synthesis recovers an arbitrary smooth real
function on the product torus pointwise. -/
theorem unitNativeKernelFourierSynthesis_fourier
    (F : C(UnitTorus × UnitTorus, ℂ)) (hF : ContDiff ℝ ∞ (unitProductLift F))
    (hReal : ∀ x, (F x).im = 0) (x : UnitTorus × UnitTorus) :
    ((unitNativeKernelFourierSynthesis (unitNativeProductTest F hF) x : ℝ) : ℂ) = F x := by
  let t (p : RealTorusMode × RealTorusMode) :=
    unitNativeProductRealFourierCoefficient F p *
      (realTorusModeFn p.1 x.1 * realTorusModeFn p.2 x.2)
  let e : (Grid 4 × Grid 4) × (Bool × Bool) ≃ RealTorusMode × RealTorusMode :=
    { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
      invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsAbs : Summable (fun p ↦ |unitNativeProductRealFourierCoefficient F p|) := by
    simpa only [pow_zero, one_mul] using unitNativeProductRealFourierCoefficient_summable F hF 0
  have hs : Summable t := by
    refine Summable.of_norm_bounded _ hsAbs fun p ↦ ?_
    simp only [t, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (mul_le_one₀ (abs_realTorusModeFn p.1 x.1) (abs_nonneg _) (abs_realTorusModeFn p.2 x.2))
  have hSynth : HasSum (fun p ↦ (t p : ℂ)) ((∑' p, t p : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum hs.hasSum
  change ((∑' p, t p : ℝ) : ℂ) = F x
  apply hSynth.unique
  let T (p : (Grid 4 × Grid 4) × (Bool × Bool)) : ℂ := (t (e p) : ℂ)
  have hT : Summable T := ((Complex.ofRealCLM.hasSum hs.hasSum).summable).comp_injective e.injective
  change HasSum (fun p ↦ (t p : ℂ)) (F x)
  suffices hh : (∑' p, ∑' b, T (p, b)) = F x by
    apply e.hasSum_iff.mp
    refine hT.hasSum_iff.mpr ?_
    rwa [hT.tsum_prod (f := T)]
  let d (p : Grid 4 × Grid 4) :=
    unitNativeProductFourierCoefficient F p.1 p.2 *
      (torusOperatorModeFn 1 p.1 x.1 * torusOperatorModeFn 1 p.2 x.2)
  let negIndex : Grid 4 ≃ Grid 4 :=
    { toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg }
  have hD : HasSum d (F x) := hasSum_unitNativeProductFourier F hF x
  have hD₁ : HasSum (fun p : Grid 4 × Grid 4 ↦ d (-p.1, p.2)) (F x) :=
    (Equiv.prodCongr negIndex (Equiv.refl _)).hasSum_iff.mpr hD
  have hD₂ : HasSum (fun p : Grid 4 × Grid 4 ↦ d (p.1, -p.2)) (F x) :=
    (Equiv.prodCongr (Equiv.refl _) negIndex).hasSum_iff.mpr hD
  have hD₃ : HasSum (fun p : Grid 4 × Grid 4 ↦ d (-p.1, -p.2)) (F x) :=
    (Equiv.prodCongr negIndex negIndex).hasSum_iff.mpr hD
  have hMain := (((hD.add hD₁).add hD₂).add hD₃).mul_left (1 / 4 : ℂ)
  have hVal : (1 / 4 : ℂ) * (F x + F x + F x + F x) = F x := by ring
  rw [hVal] at hMain
  refine (hMain.congr_fun fun p ↦ ?_).tsum_eq
  rw [tsum_fintype, Fintype.sum_prod_type]
  simpa only [T, e, Equiv.coe_fn_mk, t, Complex.ofReal_mul, d, mul_assoc]
    using unitNativeProductRealFourierGroup F hReal p.1 p.2 x

theorem unitNativeProductTest_eq_iff {F H : C(UnitTorus × UnitTorus, ℂ)}
    (hF : ContDiff ℝ ∞ (unitProductLift F)) (hH : ContDiff ℝ ∞ (unitProductLift H))
    (hFReal : ∀ x, (F x).im = 0) (hHReal : ∀ x, (H x).im = 0) :
    unitNativeProductTest F hF = unitNativeProductTest H hH ↔ F = H := by
  constructor
  · intro h
    ext x
    rw [← unitNativeKernelFourierSynthesis_fourier F hF hFReal x,
      ← unitNativeKernelFourierSynthesis_fourier H hH hHReal x, h]
  · rintro rfl
    rfl

end FixedMass
