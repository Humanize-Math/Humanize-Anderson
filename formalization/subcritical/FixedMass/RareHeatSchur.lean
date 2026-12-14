import FixedMass.RareCenteredChart
import Mathlib.MeasureTheory.Integral.Prod

/-! The squared norm bound for an integral kernel with finite row and
column masses. The measures may be restricted to the observation and source sets. -/

open Function MeasureTheory Filter
open scoped ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem integral_sq_apply_kernel_row_le
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {k u : Y → ℝ}
    (hk : Measurable k) (hu : Measurable u) (h₀ : ∀ y, 0 ≤ k y)
    (hK : Integrable k ν) (hKU : Integrable (fun y => k y * u y ^ 2) ν)
    (hM : (∫ y, k y ∂ν) ≤ 1) :
    Integrable (fun y => k y * u y) ν ∧
      (∫ y, k y * u y ∂ν) ^ 2 ≤ ∫ y, k y * u y ^ 2 ∂ν := by
  let A (y : Y) := Real.sqrt (k y)
  let B (y : Y) := A y * ‖u y‖
  have hA (y : Y) : 0 ≤ A y := Real.sqrt_nonneg _
  have hB (y : Y) : 0 ≤ B y := mul_nonneg (hA y) (norm_nonneg _)
  have hAm : Measurable A := Real.continuous_sqrt.measurable.comp hk
  have hBm : Measurable B := hAm.mul hu.norm
  have hAsq (y : Y) : A y ^ (2 : ℕ) = k y := Real.sq_sqrt (h₀ y)
  have hBsq (y : Y) : B y ^ (2 : ℕ) = k y * u y ^ 2 := by
    dsimp only [B]
    rw [mul_pow,hAsq,Real.norm_eq_abs,sq_abs]
  have hAL : MemLp A 2 ν := (memLp_two_iff_integrable_sq hAm.aestronglyMeasurable).2
    (by simpa only [hAsq] using hK)
  have hBL : MemLp B 2 ν := (memLp_two_iff_integrable_sq hBm.aestronglyMeasurable).2
    (by simpa only [hBsq] using hKU)
  have hAB (y : Y) : A y * B y = ‖k y * u y‖ := by
    dsimp only [B]
    rw [norm_mul, Real.norm_of_nonneg (h₀ y), ← mul_assoc, ← pow_two, hAsq]
  have hInt : Integrable (fun y => A y * B y) ν := hAL.integrable_mul hBL
  have hInt' : Integrable (fun y => k y * u y) ν := by
    apply hInt.mono' (hk.mul hu).aestronglyMeasurable
    exact .of_forall fun y => (hAB y).ge
  refine ⟨hInt',?_⟩
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hA) (.of_forall hB) (by rwa [hTwo]) (by rwa [hTwo])
  have hCs : (∫ y, A y * B y ∂ν) ≤
      Real.sqrt (∫ y, k y ∂ν) * Real.sqrt (∫ y, k y * u y ^ 2 ∂ν) := by
    simpa only [Real.sqrt_eq_rpow,show (2 : ℝ) = (2 : ℕ) by norm_num,Real.rpow_natCast,
      hAsq,hBsq] using hHolder
  let g := ∫ y, k y * u y ∂ν
  have hNorm : ‖g‖ ≤ Real.sqrt (∫ y, k y * u y ^ 2 ∂ν) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [← hAB]
    refine hCs.trans ?_
    nth_rw 2 [← one_mul (Real.sqrt (∫ y, k y * u y ^ 2 ∂ν))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hM
  calc
    g ^ 2 = ‖g‖ ^ 2 := by rw [Real.norm_eq_abs,sq_abs]
    _ ≤ (Real.sqrt (∫ y, k y * u y ^ 2 ∂ν)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ = _ := Real.sq_sqrt (integral_nonneg fun y => mul_nonneg (h₀ y) (sq_nonneg _))

theorem integral_sq_apply_kernel_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {k : X × Y → ℝ} (hk : Measurable k) (h₀ : ∀ z, 0 ≤ k z)
    {D C : ℝ} (hD : ∀ z, k z ≤ D) (_hC : 0 ≤ C)
    (hRowInt : ∀ x, Integrable (fun y => k (x,y)) ν)
    (hColInt : ∀ᵐ y ∂ν, Integrable (fun x => k (x,y)) μ)
    (hRow : ∀ x, (∫ y, k (x,y) ∂ν) ≤ 1)
    (hCol : ∀ᵐ y ∂ν, (∫ x, k (x,y) ∂μ) ≤ C)
    {u : Y → ℝ} (hu : Measurable u) (hu₂ : Integrable (fun y => u y ^ 2) ν) :
    let g (x : X) := ∫ y, k (x,y) * u y ∂ν
    (∀ x, Integrable (fun y => k (x,y) * u y) ν) ∧
      Integrable (fun x => g x ^ 2) μ ∧
      (∫ x, g x ^ 2 ∂μ) ≤ C * ∫ y, u y ^ 2 ∂ν := by
  intro g
  let F (z : X × Y) := k z * u z.2 ^ 2
  have hF (z : X × Y) : 0 ≤ F z := mul_nonneg (h₀ z) (sq_nonneg _)
  have hFm : Measurable F := hk.mul (hu.comp measurable_snd |>.pow_const 2)
  have hFInt : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff' hFm.aestronglyMeasurable).2
    refine ⟨?_,?_⟩
    · filter_upwards [hColInt] with y hy
      exact hy.mul_const (u y ^ 2)
    · refine (hu₂.const_mul C).mono' hFm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [hCol] with y hy
      simp_rw [Real.norm_of_nonneg (hF (_,y))]
      change ‖∫ x, k (x,y) * u y ^ 2 ∂μ‖ ≤ C * u y ^ 2
      rw [Real.norm_of_nonneg (integral_nonneg fun x => mul_nonneg (h₀ (x,y)) (sq_nonneg _)),
        integral_mul_const]
      exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  have hUInt (x : X) : Integrable (fun y => k (x,y) * u y ^ 2) ν := by
    apply (hu₂.const_mul D).mono' ((hk.comp (measurable_const.prodMk measurable_id)).mul
      (hu.pow_const 2)).aestronglyMeasurable
    exact .of_forall fun y => by
      change ‖k (x,y) * u y ^ 2‖ ≤ D * u y ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (h₀ (x,y)) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hD (x,y)) (sq_nonneg _)
  have hPoint (x : X) : Integrable (fun y => k (x,y) * u y) ν ∧
      g x ^ 2 ≤ ∫ y, F (x,y) ∂ν := by
    exact integral_sq_apply_kernel_row_le (hk.comp (measurable_const.prodMk measurable_id))
      hu (fun y => h₀ (x,y)) (hRowInt x) (hUInt x) (hRow x)
  have hgMeas : StronglyMeasurable g :=
    (hk.mul (hu.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  have hgInt : Integrable (fun x => g x ^ 2) μ :=
    hFInt.integral_prod_left.mono' (hgMeas.measurable.pow_const 2).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hPoint x).2)
  refine ⟨fun x => (hPoint x).1,hgInt,(integral_mono hgInt hFInt.integral_prod_left
    fun x => (hPoint x).2).trans ?_⟩
  rw [integral_integral_swap (f := fun x y => F (x,y)) hFInt,← integral_const_mul]
  refine integral_mono_ae hFInt.integral_prod_right (hu₂.const_mul C) ?_
  filter_upwards [hCol] with y hy
  change (∫ x, k (x,y) * u y ^ 2 ∂μ) ≤ C * u y ^ 2
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)

theorem rareL2_integral_sq (u : EuclideanRealL2) :
    (∫ x, u x ^ (2 : ℕ)) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  exact .of_forall fun x => by
    change u x ^ (2 : ℕ) = ⟪u x,u x⟫_ℝ
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

end FixedMass
