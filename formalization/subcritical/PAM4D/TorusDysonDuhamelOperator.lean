import PAM4D.BoundedKernelComposition
import PAM4D.BoundedKernelIntegral
import PAM4D.TorusDysonTime
import PAM4D.TorusFreeHeatLaplace
import PAM4D.NoiseMultiplication

/-! Duhamel's equation holds for the actual physical L² Dyson
operator, with the time integral in operator norm. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal ContinuousMap

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

private theorem compactHeat_nonneg (t : ℝ) (x : PAMTorus L) : 0 ≤ compactTorusHeat4 L t x :=
  periodHeat4Real_nonneg _ _ _

private theorem compactHeat_prod_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : PAMTorus L) :
    Integrable (fun z => compactTorusHeat4 L s (x-z) * compactTorusHeat4 L t (z-y)) := by
  obtain ⟨C,hC,hHeat⟩ := periodHeat4Real_uniform
  have hM : Measurable (fun z => compactTorusHeat4 L s (x-z) * compactTorusHeat4 L t (z-y)) :=
    ((compactTorusHeat4_measurable L s).comp (measurable_const.sub measurable_id)).mul
      ((compactTorusHeat4_measurable L t).comp (measurable_id.sub_const _))
  refine memLp_one_iff_integrable.mp (MemLp.of_bound hM.aestronglyMeasurable
      ((C * (s⁻¹ ^ 2 + L⁻¹ ^ 4)) * (C * (t⁻¹ ^ 2 + L⁻¹ ^ 4))) (.of_forall fun z => ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (compactHeat_nonneg _ _) (compactHeat_nonneg _ _))]
  exact mul_le_mul (hHeat (Fact.out : 0 < L) hs _) (hHeat (Fact.out : 0 < L) ht _)
    (compactHeat_nonneg _ _) (by positivity)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem compactTorusDysonOperator_duhamel (U : C(PAMTorus L, ℂ))
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    compactTorusDysonOperator U.continuous.measurable hM hUM ht =
      torusFreeHeatPositive L t + ∫ s in Ioo (0 : ℝ) t,
        torusFreeHeatPositive L (t-s) * torusMultiplication U *
          compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s := by
  let μ : Measure (PAMTorus L) := volume
  let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
  letI : MeasurableSpace.CountablyGenerated (PAMTorus L) := BorelSpace.countablyGenerated
  let hU := U.continuous.measurable
  let P (s : ℝ) := torusHeatKernel L s
  let D (s : ℝ) (z : PAMTorus L × PAMTorus L) := if 0 < s then compactTorusDysonKernel U s z else 0
  let H (s : ℝ) (z : PAMTorus L × PAMTorus L) := P (t-s) z * U z.2
  let K (z : ℝ × (PAMTorus L × PAMTorus L)) :=
    if z.1 ∈ Ioo (0 : ℝ) t then boundedKernelCompose μ (H z.1) (D z.1) z.2 else 0
  have hD : Measurable (Function.uncurry D) := compactTorusDysonKernelPositive_joint_measurable hU hM hUM
  have hP : Measurable (Function.uncurry P) := by
    change Measurable (fun z : ℝ × PAMTorus L × PAMTorus L => torusHeatKernel L z.1 z.2)
    have hEq (z : ℝ × PAMTorus L × PAMTorus L) :
        torusHeatKernel L z.1 z.2 = ((compactTorusHeatTransition L z.1 z.2.1 z.2.2).toReal : ℂ) := by
      simp only [torusHeatKernel, compactTorusHeatTransition, ENNReal.toReal_ofReal (compactHeat_nonneg _ _)]
    simp_rw [hEq]
    exact Complex.continuous_ofReal.measurable.comp (compactTorusHeatTransition_joint_measurable (L := L)).ennreal_toReal
  have hH : Measurable (Function.uncurry H) := by
    have hArg : Measurable (fun z : ℝ × PAMTorus L × PAMTorus L => (t - z.1,z.2)) :=
      (measurable_const.sub measurable_fst).prodMk measurable_snd
    exact (hP.comp hArg).mul (hU.comp (measurable_snd.comp measurable_snd))
  have hK : Measurable K := by
    exact Measurable.ite (measurable_fst measurableSet_Ioo)
      (boundedKernelCompose_family_measurable (μ := μ) hH hD) measurable_const
  obtain ⟨C,hC,hHeat⟩ := periodHeat4Real_uniform
  let B (s : ℝ) := C * (s⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hB (s : ℝ) : 0 ≤ B s := by dsimp [B]; positivity
  have hPBound {s : ℝ} (hs : 0 < s) (z : PAMTorus L × PAMTorus L) : ‖P s z‖ ≤ B s := by
    change ‖(compactTorusHeat4 L s (z.1-z.2) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (compactHeat_nonneg _ _)]
    exact hHeat (Fact.out : 0 < L) hs _
  let A := M * Real.exp (M*t) * B t
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hM (Real.exp_nonneg _)) (hB t)
  have hComposeBound (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) (z : PAMTorus L × PAMTorus L) :
      ‖boundedKernelCompose μ (H s) (D s) z‖ ≤ A := by
    let F (x : PAMTorus L) := compactTorusHeat4 L (t-s) (z.1-x) * compactTorusHeat4 L s (x-z.2)
    have hFI : Integrable F μ := compactHeat_prod_integrable (sub_pos.mpr hs.2) hs.1 z.1 z.2
    have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hM)
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x, (M * Real.exp (M*t)) * F x ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
          (hFI.const_mul _) (.of_forall fun x => ?_)
        have hN := compactTorusDysonKernel_norm_bound U hM hUM hs.1 (x,z.2)
        simp only [H, D, P, F, if_pos hs.1, torusHeatKernel, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (compactHeat_nonneg _ _)]
        calc
          _ ≤ (compactTorusHeat4 L (t-s) (z.1-x) * M) *
            (compactTorusHeat4 L s (x-z.2) * Real.exp (M*t)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hUM x) (compactHeat_nonneg _ _))
              (hN.trans (mul_le_mul_of_nonneg_left hE (compactHeat_nonneg _ _))) (norm_nonneg _)
              (mul_nonneg (compactHeat_nonneg _ _) hM)
          _ = _ := by ring
      _ = M * Real.exp (M*t) * compactTorusHeat4 L t (z.1-z.2) := by
        rw [integral_const_mul, compactTorusHeat4_semigroup L (sub_pos.mpr hs.2) hs.1, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hHeat (Fact.out : 0 < L) ht _) (mul_nonneg hM (Real.exp_nonneg _))
  have hBound (s : ℝ) (z : PAMTorus L × PAMTorus L) : ‖K (s,z)‖ ≤ A := by
    by_cases hs : s ∈ Ioo (0 : ℝ) t
    · simpa only [K, if_pos hs] using hComposeBound s hs z
    · simpa only [K, if_neg hs, norm_zero] using hA
  let hm (s : ℝ) : Measurable (fun z => K (s,z)) := hK.comp (measurable_const.prodMk measurable_id)
  let T (s : ℝ) := boundedIntegralKernelOperator (μ := μ) (hm s) hA (hBound s)
  have hTEq (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) : T s =
      torusFreeHeatPositive L (t-s) * torusMultiplication U *
        compactTorusDysonOperatorPositive hU hM hUM s := by
    have hs' := sub_pos.mpr hs.2
    rw [torusFreeHeatPositive, dif_pos hs', compactTorusDysonOperatorPositive, dif_pos hs.1,
      ← torusHeatIntegralOperator_eq_fourier]
    let hPm : Measurable (P (t-s)) := torusHeatKernel_measurable (L := L) (t-s)
    let hPD := hPBound hs'
    let hHm : Measurable (H s) := hPm.mul (hU.comp measurable_snd)
    let hHB (z : PAMTorus L × PAMTorus L) : ‖H s z‖ ≤ B (t-s) * M :=
      (norm_mul_le _ _).trans (mul_le_mul (hPD z) (hUM z.2) (norm_nonneg _) (hB _))
    have h1 : torusHeatIntegralOperator (L := L) (t-s) hs' * torusMultiplication U =
        boundedIntegralKernelOperator (μ := μ) hHm (mul_nonneg (hB _) hM) hHB := by
      have h := boundedIntegralKernelOperator_mul_pointwise (μ := μ) hPm (hB _) (mul_nonneg (hB _) hM)
        hPD hU (torusMultiplication U) (torusMultiplication_coe U) hHB
      exact h
    rw [h1]
    have hDm := compactTorusDysonKernel_measurable hU hM hUM hs.1
    let D_B := B s * Real.exp (M*s)
    have hDB₀ : 0 ≤ D_B := mul_nonneg (hB s) (Real.exp_nonneg _)
    have hDB (z : PAMTorus L × PAMTorus L) : ‖compactTorusDysonKernel U s z‖ ≤ D_B :=
      (compactTorusDysonKernel_norm_bound U hM hUM hs.1 z).trans (mul_le_mul_of_nonneg_right
        (hHeat (Fact.out : 0 < L) hs.1 _) (Real.exp_nonneg _))
    have hComp (z : PAMTorus L × PAMTorus L) :
        ‖boundedKernelCompose μ (H s) (compactTorusDysonKernel U s) z‖ ≤ A := by
      simpa only [D, if_pos hs.1] using hComposeBound s hs z
    have hMul := boundedIntegralKernelOperator_mul (μ := μ) hHm hDm
      (mul_nonneg (hB _) hM) hDB₀ hA hHB hDB hComp
    have hT : T s = boundedIntegralKernelOperator (boundedKernelCompose_measurable hHm hDm) hA hComp :=
      boundedIntegralKernelOperator_congr (hm s) (boundedKernelCompose_measurable hHm hDm)
        hA hA (hBound s) hComp (fun z => by simp only [K, if_pos hs, D, if_pos hs.1])
    rw [hT, ← hMul]
    rfl
  have hTS : StronglyMeasurable T :=
    stronglyMeasurable_boundedIntegralKernelOperator_family (μ := μ) hK (fun _ => hA) hBound
  have hTI : Integrable T ν := by
    let E := (μ.prod μ).real univ * A^2
    have hE' (s : ℝ) : (∫ z, ‖K (s,z)‖ ^ 2 ∂μ.prod μ) ≤ E := by
      change _ ≤ (μ.prod μ).real univ * A^2
      rw [← smul_eq_mul, ← integral_const]
      exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _) (.of_forall fun z =>
        pow_le_pow_left₀ (norm_nonneg _) (hBound s z) _)
    refine Integrable.mono' (f := T) (integrable_const (Real.sqrt E)) hTS.aestronglyMeasurable
      (.of_forall fun s => (boundedIntegralKernelOperator_hilbertSchmidt_bound (hm s) hA (hBound s)).trans
        (Real.sqrt_le_sqrt (hE' s)))
  have hInt : (∫ s, T s ∂ν) = boundedIntegralKernelOperator
      (boundedKernelAverage_measurable (ν := ν) hK)
      (mul_nonneg (MeasureTheory.measureReal_nonneg (μ := ν)) hA)
      (boundedKernelAverage_norm_le (ν := ν) hBound) :=
    boundedIntegralKernelOperator_integral hK hA hBound hTI
  have hTimeEq : (∫ s, T s ∂ν) = ∫ s in Ioo (0 : ℝ) t,
      torusFreeHeatPositive L (t-s) * torusMultiplication U * compactTorusDysonOperatorPositive hU hM hUM s :=
    setIntegral_congr_fun measurableSet_Ioo hTEq
  have hDuhamel (z : PAMTorus L × PAMTorus L) :
      compactTorusDysonKernel U t z - P t z = boundedKernelAverage ν K z := by
    rw [compactTorusDysonKernel_duhamel hU hM hUM ht z.1 z.2, add_sub_cancel_left]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    simp only [K, if_pos hs, boundedKernelCompose, H, D, if_pos hs.1, P, torusHeatKernel,
      Complex.real_smul, mul_assoc]
    rfl
  rw [← hTimeEq, hInt, torusFreeHeatPositive, dif_pos ht, ← torusHeatIntegralOperator_eq_fourier]
  let hDm := compactTorusDysonKernel_measurable hU hM hUM ht
  have hG₀ : 0 ≤ B t * Real.exp (M*t) := mul_nonneg (hB t) (Real.exp_nonneg _)
  have hG (z : PAMTorus L × PAMTorus L) : ‖compactTorusDysonKernel U t z‖ ≤ B t * Real.exp (M*t) :=
    (compactTorusDysonKernel_norm_bound U hM hUM ht z).trans
      (mul_le_mul_of_nonneg_right (hHeat (Fact.out : 0 < L) ht _) (Real.exp_nonneg _))
  let hPm : Measurable (P t) := torusHeatKernel_measurable (L := L) t
  have hFinal :
      compactTorusDysonOperator hU hM hUM ht - torusHeatIntegralOperator (L := L) t ht =
        boundedIntegralKernelOperator (boundedKernelAverage_measurable (ν := ν) hK)
          (mul_nonneg (MeasureTheory.measureReal_nonneg (μ := ν)) hA)
          (boundedKernelAverage_norm_le (ν := ν) hBound) := by
    change boundedIntegralKernelOperator hDm hG₀ hG - boundedIntegralKernelOperator hPm (hB t) (hPBound ht) = _
    rw [boundedIntegralKernelOperator_sub]
    exact boundedIntegralKernelOperator_congr _ _ _ _ _ _ hDuhamel
  rw [← hFinal]
  abel

end PAM4D
