import FixedMass.DistributionSmooth
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth periodic functions from rapid Fourier series

Derivative bounds on the lifted trigonometric modes allow all weighted
summability orders to be used in the smooth series theorem.
-/

open Function MeasureTheory PAM4D
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem nat_le_smooth (n : ℕ) : (n : ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

private def unitTorusPhase (k : Grid 4) : Coordinates 4 →L[ℝ] ℝ :=
  ∑ j : Fin 4, periodicFrequency 1 k j • ContinuousLinearMap.proj j

private theorem unitTorusPhase_apply (k : Grid 4) (x : Coordinates 4) :
    unitTorusPhase k x = ∑ j : Fin 4, periodicFrequency 1 k j * x j := by
  simp [unitTorusPhase, ContinuousLinearMap.sum_apply]

private theorem unitTorusMonomial_lift (k : Grid 4) (x : Coordinates 4) :
    torusFourierMonomial (L := 1) k (torusProjection4 1 x) =
      Complex.exp ((unitTorusPhase k x : ℂ) * Complex.I) := by
  change (∏ j : Fin 4, fourier (k j) (x j : AddCircle (1 : ℝ))) = _
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [unitTorusPhase_apply, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [periodicFrequency, gridPoint, div_one]
  push_cast
  ring

private theorem unitTorusPhase_norm_le (k : Grid 4) :
    ‖unitTorusPhase k‖ ≤ 4 * unitTorusModeWeight (k, false) := by
  calc
    _ ≤ ∑ j : Fin 4, ‖periodicFrequency 1 k j •
        (ContinuousLinearMap.proj j : Coordinates 4 →L[ℝ] ℝ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, unitTorusModeWeight (k, false) := by
      apply Finset.sum_le_sum
      intro j _
      have hProj : ‖(ContinuousLinearMap.proj j : Coordinates 4 →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm x j
      let ξ := periodicFrequency 1 k
      have hScalar : |ξ j| ≤ unitTorusModeWeight (k, false) := by
        have hsq : ξ j ^ 2 ≤ ∑ i : Fin 4, ξ i ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i)) (Finset.mem_univ _)
        change |ξ j| ≤ 1 + ∑ i : Fin 4, ξ i ^ 2
        have h := sq_nonneg (|ξ j| - 1)
        nlinarith [sq_abs (ξ j)]
      refine (norm_smul_le (periodicFrequency 1 k j)
        (ContinuousLinearMap.proj j : Coordinates 4 →L[ℝ] ℝ)).trans ?_
      rw [Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hProj).trans hScalar
    _ = _ := by simp

private def unitTorusTrig (b : Bool) : ℝ → ℝ :=
  if b then Real.sin else Real.cos

private theorem unitTorusTrig_contDiff (b : Bool) : ContDiff ℝ ∞ (unitTorusTrig b) := by
  cases b
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

private theorem unitTorusTrig_iteratedDeriv_norm_le (n : ℕ) (b : Bool) (x : ℝ) :
    ‖iteratedDeriv n (unitTorusTrig b) x‖ ≤ 1 := by
  induction n generalizing b with
  | zero =>
    cases b
    · simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using Real.abs_cos_le_one x
    · simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using Real.abs_sin_le_one x
  | succ n ih =>
    cases b
    · change ‖iteratedDeriv (n + 1) Real.cos x‖ ≤ 1
      rw [iteratedDeriv_succ', Real.deriv_cos', iteratedDeriv_neg, norm_neg]
      exact ih true
    · change ‖iteratedDeriv (n + 1) Real.sin x‖ ≤ 1
      rw [iteratedDeriv_succ', Real.deriv_sin]
      exact ih false

private theorem realTorusModeFn_lift (i : RealTorusMode) :
    (fun x : Coordinates 4 ↦ realTorusModeFn i (torusProjection4 1 x)) =
      unitTorusTrig i.2 ∘ unitTorusPhase i.1 := by
  obtain ⟨k, b⟩ := i
  funext x
  rw [realTorusModeFn, unitTorusMonomial_lift]
  cases b
  · exact Complex.exp_ofReal_mul_I_re _
  · exact Complex.exp_ofReal_mul_I_im _

theorem contDiff_realTorusModeFn_lift (i : RealTorusMode) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ realTorusModeFn i (torusProjection4 1 x)) := by
  rw [realTorusModeFn_lift]
  exact (unitTorusTrig_contDiff i.2).comp (unitTorusPhase i.1).contDiff

theorem norm_iteratedFDeriv_realTorusModeFn_lift (n : ℕ) (i : RealTorusMode) (x : Coordinates 4) :
    ‖iteratedFDeriv ℝ n (fun z : Coordinates 4 ↦ realTorusModeFn i (torusProjection4 1 z)) x‖ ≤
      (4 * unitTorusModeWeight i) ^ n := by
  rw [realTorusModeFn_lift, (unitTorusPhase i.1).iteratedFDeriv_comp_right
    (unitTorusTrig_contDiff i.2) x (nat_le_smooth n)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) <|
    unitTorusTrig_iteratedDeriv_norm_le n _ _).trans ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (unitTorusPhase_norm_le i.1) _

/-- Every rapidly decreasing real expansion synthesizes a periodic
continuous function by an absolutely and uniformly convergent series. -/
def unitNativeFourierSynthesis (u : FourierDistribution.RapidTest unitTorusModeWeight) :
    C(UnitTorus, ℝ) where
  toFun x := ∑' i, u.1 i * realTorusModeFn i x
  continuous_toFun := by
    have hs : Summable (fun i ↦ |u.1 i|) := by simpa using u.2 0
    refine continuous_tsum (fun i ↦ continuous_const.mul (continuous_realTorusModeFn i)) hs
      fun i x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_realTorusModeFn i x)

theorem contDiff_unitNativeFourierSynthesis
    (u : FourierDistribution.RapidTest unitTorusModeWeight) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ unitNativeFourierSynthesis u (torusProjection4 1 x)) := by
  let c (i : RealTorusMode) (x : Coordinates 4) :=
    u.1 i • realTorusModeFn i (torusProjection4 1 x)
  let B (n : ℕ) (i : RealTorusMode) := (4 : ℝ) ^ n * (unitTorusModeWeight i ^ n * |u.1 i|)
  have hB (n : ℕ) : Summable (B n) := (u.2 n).mul_left _
  have hc (i : RealTorusMode) : ContDiff ℝ ∞ (c i) :=
    (contDiff_realTorusModeFn_lift i).const_smul _
  change ContDiff ℝ ∞ (fun x ↦ ∑' i, c i x)
  refine contDiff_tsum hc (v := B) (fun n _ ↦ hB n) fun n i x _ ↦ ?_
  rw [show iteratedFDeriv ℝ n (c i) x = u.1 i • iteratedFDeriv ℝ n
      (fun z : Coordinates 4 ↦ realTorusModeFn i (torusProjection4 1 z)) x from
      iteratedFDeriv_const_smul_apply'
        ((contDiff_realTorusModeFn_lift i).of_le (nat_le_smooth n)).contDiffAt]
  refine (norm_smul_le (u.1 i) (iteratedFDeriv ℝ n
    (fun z : Coordinates 4 ↦ realTorusModeFn i (torusProjection4 1 z)) x)).trans ?_
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |u.1 i| * (4 * unitTorusModeWeight i) ^ n :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_realTorusModeFn_lift n i x) (abs_nonneg _)
    _ = B n i := by simp only [B, mul_pow]; ring

/-- Synthesizing the Fourier coefficients of a native real smooth test
recovers the original test pointwise. -/
theorem unitNativeFourierSynthesis_fourier (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (hReal : ∀ x, (F x).im = 0) (x : UnitTorus) :
    ((unitNativeFourierSynthesis (unitNativeTest F hF) x : ℝ) : ℂ) = F x := by
  let a := unitNativeRealFourierCoefficient F
  let c (i : RealTorusMode) : C(UnitTorus, ℂ) :=
    ⟨fun y ↦ (realTorusModeFn i y : ℂ),
     Complex.continuous_ofReal.comp (continuous_realTorusModeFn i)⟩
  let d (i : RealTorusMode) := (a i : ℂ) • c i
  have ha : Summable (fun i ↦ |a i|) := by
    simpa [a] using unitNativeRealFourierCoefficient_summable F hF 0
  have hd : Summable d := by
    refine Summable.of_norm_bounded _ ha fun i ↦ ?_
    have hc : ‖c i‖ ≤ 1 := (ContinuousMap.norm_le (c i) zero_le_one).2 (fun y ↦ by
      simpa only [c, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
        using abs_realTorusModeFn i y)
    rw [show ‖d i‖ = |a i| * ‖c i‖ by simp [d, norm_smul, Real.norm_eq_abs]]
    exact mul_le_of_le_one_right (abs_nonneg _) hc
  let η := ContinuousMap.toLp (E := ℂ) 2 (volume : Measure UnitTorus) ℂ
  have he (i : RealTorusMode) : η (c i) = complexRealTorusMode i := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (volume : Measure UnitTorus) (c i)).trans
      (complexRealTorusMode_coe i).symm
  have hL2 : HasSum (η ∘ d) (η F) := by
    simpa only [Function.comp_def, d, map_smul, he, a, η, torusInitialDataL2]
      using hasSum_unitNativeRealFourier F hF hReal
  have hSum := ContinuousMap.hasSum_of_hasSum_Lp hd hL2
  have hPoint := (ContinuousMap.evalCLM ℂ x).hasSum hSum
  have hRealSum : Summable (fun i ↦ a i * realTorusModeFn i x) := by
    refine Summable.of_norm_bounded _ ha fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_realTorusModeFn i x)
  have hSynth := Complex.ofRealCLM.hasSum hRealSum.hasSum
  exact hSynth.unique (by
    simpa only [d, c, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.coe_mk, Complex.ofRealCLM_apply, Complex.ofReal_mul] using hPoint)

private theorem norm_iteratedFDeriv_mode_comp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : E →L[ℝ] Coordinates 4) (hP : ‖P‖ ≤ 1) (n : ℕ)
    (i : RealTorusMode) (x : E) :
    ‖iteratedFDeriv ℝ n
      ((fun z : Coordinates 4 ↦ realTorusModeFn i (torusProjection4 1 z)) ∘ P) x‖ ≤
      (4 * unitTorusModeWeight i) ^ n := by
  rw [P.iteratedFDeriv_comp_right (contDiff_realTorusModeFn_lift i) x (nat_le_smooth n)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)).trans
    (norm_iteratedFDeriv_realTorusModeFn_lift n i (P x))

private def unitTorusTensorMode (p : RealTorusMode × RealTorusMode)
    (x : UnitTorus × UnitTorus) : ℝ :=
  realTorusModeFn p.1 x.1 * realTorusModeFn p.2 x.2

private theorem unitTorusTensorMode_continuous (p : RealTorusMode × RealTorusMode) :
    Continuous (unitTorusTensorMode p) :=
  ((continuous_realTorusModeFn p.1).comp continuous_fst).mul
    ((continuous_realTorusModeFn p.2).comp continuous_snd)

private theorem abs_unitTorusTensorMode (p : RealTorusMode × RealTorusMode)
    (x : UnitTorus × UnitTorus) : |unitTorusTensorMode p x| ≤ 1 := by
  rw [unitTorusTensorMode, abs_mul]
  exact mul_le_one₀ (abs_realTorusModeFn p.1 x.1) (abs_nonneg _)
    (abs_realTorusModeFn p.2 x.2)

private theorem unitTorusTensorMode_contDiff (p : RealTorusMode × RealTorusMode) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 × Coordinates 4 ↦
      unitTorusTensorMode p (torusProjection4 1 x.1, torusProjection4 1 x.2)) :=
  ((contDiff_realTorusModeFn_lift p.1).comp contDiff_fst).mul
    ((contDiff_realTorusModeFn_lift p.2).comp contDiff_snd)

private def unitTorusTensorDerivativeConstant (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) * 4 ^ n

set_option maxHeartbeats 500000 in
private theorem norm_iteratedFDeriv_unitTorusTensorMode (n : ℕ)
    (p : RealTorusMode × RealTorusMode) (x : Coordinates 4 × Coordinates 4) :
    ‖iteratedFDeriv ℝ n (fun z : Coordinates 4 × Coordinates 4 ↦
      unitTorusTensorMode p (torusProjection4 1 z.1, torusProjection4 1 z.2)) x‖ ≤
      unitTorusTensorDerivativeConstant n * unitTorusKernelWeight p ^ n := by
  let l (z : Coordinates 4 × Coordinates 4) := realTorusModeFn p.1 (torusProjection4 1 z.1)
  let r (z : Coordinates 4 × Coordinates 4) := realTorusModeFn p.2 (torusProjection4 1 z.2)
  have hl : ContDiff ℝ ∞ l := (contDiff_realTorusModeFn_lift p.1).comp contDiff_fst
  have hr : ContDiff ℝ ∞ r := (contDiff_realTorusModeFn_lift p.2).comp contDiff_snd
  have hw (i : RealTorusMode) := zero_le_one.trans (one_le_unitTorusModeWeight i)
  have hWL : 4 * unitTorusModeWeight p.1 ≤ 4 * unitTorusKernelWeight p :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hw _) (one_le_unitTorusModeWeight _)) (by norm_num)
  have hWR : 4 * unitTorusModeWeight p.2 ≤ 4 * unitTorusKernelWeight p :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hw _) (one_le_unitTorusModeWeight _)) (by norm_num)
  have hFst : ‖ContinuousLinearMap.fst ℝ (Coordinates 4) (Coordinates 4)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa only [one_mul] using norm_fst_le z
  have hSnd : ‖ContinuousLinearMap.snd ℝ (Coordinates 4) (Coordinates 4)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa only [one_mul] using norm_snd_le z
  have hL (j : ℕ) : ‖iteratedFDeriv ℝ j l x‖ ≤ (4 * unitTorusKernelWeight p) ^ j :=
    (norm_iteratedFDeriv_mode_comp_le _ hFst j p.1 x).trans
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) (hw p.1)) hWL j)
  have hR (j : ℕ) : ‖iteratedFDeriv ℝ j r x‖ ≤ (4 * unitTorusKernelWeight p) ^ j :=
    (norm_iteratedFDeriv_mode_comp_le _ hSnd j p.2 x).trans
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) (hw p.2)) hWR j)
  change ‖iteratedFDeriv ℝ n (fun z ↦ l z * r z) x‖ ≤ _
  refine (norm_iteratedFDeriv_mul_le hl hr x (nat_le_smooth n)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (4 * unitTorusKernelWeight p) ^ n := by
      apply Finset.sum_le_sum
      intro j hj
      have h := mul_le_mul (hL j) (hR (n - j)) (norm_nonneg _)
        (pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_unitTorusKernelWeight _))) _)
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at h
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (n.choose j))
    _ = _ := by rw [← Finset.sum_mul, unitTorusTensorDerivativeConstant, mul_pow, mul_assoc]

/-- Polynomially weighted summability also synthesizes a smooth function
on the full product torus from its real tensor modes. -/
def unitNativeKernelFourierSynthesis (u : FourierDistribution.RapidTest unitTorusKernelWeight) :
    C(UnitTorus × UnitTorus, ℝ) where
  toFun x := ∑' p, u.1 p * unitTorusTensorMode p x
  continuous_toFun := by
    have hs : Summable (fun p ↦ |u.1 p|) := by simpa using u.2 0
    refine continuous_tsum (fun p ↦ continuous_const.mul (unitTorusTensorMode_continuous p)) hs
      fun p x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_unitTorusTensorMode p x)

theorem contDiff_unitNativeKernelFourierSynthesis
    (u : FourierDistribution.RapidTest unitTorusKernelWeight) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 × Coordinates 4 ↦
      unitNativeKernelFourierSynthesis u (torusProjection4 1 x.1, torusProjection4 1 x.2)) := by
  let c (p : RealTorusMode × RealTorusMode) (x : Coordinates 4 × Coordinates 4) :=
    u.1 p • unitTorusTensorMode p (torusProjection4 1 x.1, torusProjection4 1 x.2)
  let B (n : ℕ) (p : RealTorusMode × RealTorusMode) :=
    unitTorusTensorDerivativeConstant n * (unitTorusKernelWeight p ^ n * |u.1 p|)
  have hB (n : ℕ) : Summable (B n) := (u.2 n).mul_left _
  have hc (p : RealTorusMode × RealTorusMode) : ContDiff ℝ ∞ (c p) :=
    (unitTorusTensorMode_contDiff p).const_smul _
  change ContDiff ℝ ∞ (fun x ↦ ∑' p, c p x)
  refine contDiff_tsum hc (v := B) (fun n _ ↦ hB n) fun n p x _ ↦ ?_
  rw [show iteratedFDeriv ℝ n (c p) x = u.1 p • iteratedFDeriv ℝ n
      (fun z : Coordinates 4 × Coordinates 4 ↦
        unitTorusTensorMode p (torusProjection4 1 z.1, torusProjection4 1 z.2)) x from
      iteratedFDeriv_const_smul_apply'
        ((unitTorusTensorMode_contDiff p).of_le (nat_le_smooth n)).contDiffAt]
  refine (norm_smul_le (u.1 p) (iteratedFDeriv ℝ n
    (fun z : Coordinates 4 × Coordinates 4 ↦
      unitTorusTensorMode p (torusProjection4 1 z.1, torusProjection4 1 z.2)) x)).trans ?_
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |u.1 p| * (unitTorusTensorDerivativeConstant n * unitTorusKernelWeight p ^ n) :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_unitTorusTensorMode n p x) (abs_nonneg _)
    _ = B n p := by simp only [B]; ring

theorem contDiff_realTorusTensorModeFn_lift (p : RealTorusMode × RealTorusMode) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 × Coordinates 4 ↦
      realTorusModeFn p.1 (torusProjection4 1 x.1) *
        realTorusModeFn p.2 (torusProjection4 1 x.2)) :=
  unitTorusTensorMode_contDiff p

theorem norm_iteratedFDeriv_realTorusTensorModeFn_lift (n : ℕ)
    (p : RealTorusMode × RealTorusMode) (x : Coordinates 4 × Coordinates 4) :
    ‖iteratedFDeriv ℝ n (fun z : Coordinates 4 × Coordinates 4 ↦
      realTorusModeFn p.1 (torusProjection4 1 z.1) *
        realTorusModeFn p.2 (torusProjection4 1 z.2)) x‖ ≤
      8 ^ n * unitTorusKernelWeight p ^ n := by
  have h := norm_iteratedFDeriv_unitTorusTensorMode n p x
  have hSum : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [unitTorusTensorDerivativeConstant, hSum, ← mul_pow,
    show (2 : ℝ) * 4 = 8 by norm_num] at h
  exact h

end FixedMass
