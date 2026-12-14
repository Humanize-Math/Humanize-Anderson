import FixedMass.RareBesselKernel
import FixedMass.RareHeatTestEquation
import FixedMass.RareKatoApproximation

/-! The positive Bessel convolution inverts 1-Δ on the actual compact
smooth rare tests. This uses the heat equation and the time boundary
conditions of the Laplace transform. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

def rareBesselConvolution (g : Coordinates 4 → ℝ) (x : Coordinates 4) : ℝ :=
  ∫ y,rareBesselKernel (x-y)*g y

theorem rare_measurePreserving_sub_left (x : Coordinates 4) :
    MeasurePreserving (fun y => x-y) volume volume := by
  simpa only [Function.comp_def,sub_eq_add_neg,add_comm] using
    (measurePreserving_add_right (volume : Measure (Coordinates 4)) x).comp (Measure.measurePreserving_neg volume)

theorem measurable_rareScaledHeatFn_time {g : Coordinates 4 → ℝ}
    (hg : Measurable g) (x : Coordinates 4) :
    Measurable (fun t => rareScaledHeatFn t g x) :=
  ((((euclideanHeat4_measurable 1).comp measurable_snd).mul
    (hg.comp (measurable_const.sub
      ((Real.continuous_sqrt.measurable.comp measurable_fst).smul measurable_snd)))) :
    Measurable (fun p : ℝ × Coordinates 4 =>
      euclideanHeat4 1 p.2*g (x-Real.sqrt p.1 • p.2))).stronglyMeasurable.integral_prod_right' |>.measurable

theorem rareBesselConvolution_eq_timeIntegral {g : Coordinates 4 → ℝ}
    (hg : Measurable g) {C : ℝ} (hG : ∀ y, ‖g y‖ ≤ C) (x : Coordinates 4) :
    rareBesselConvolution g x = ∫ t in Ioi (0 : ℝ), Real.exp (-t)*rareScaledHeatFn t g x := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (y : Coordinates 4) (t : ℝ) := rareBesselWeight (x-y) t*g y
  have hMa : Measurable (Function.uncurry F) :=
    (measurable_rareBesselWeight.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)).mul (hg.comp measurable_fst)
  have hSec (t : ℝ) (ht : 0 < t) : Integrable (fun y => F y t) := by
    have hKer : Integrable (fun y : Coordinates 4 => euclideanHeat4 t (x-y)) :=
      ((rare_measurePreserving_sub_left x).integrable_comp
        (euclideanHeat4_measurable t).aestronglyMeasurable).2 (euclideanHeat4_integrable ht)
    refine ((hKer.const_mul (Real.exp (-t))).mul_const C).mono'
      (hMa.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (.of_forall fun y => ?_)
    change ‖rareBesselWeight (x-y) t*g y‖ ≤ rareBesselWeight (x-y) t*C
    rw [norm_mul,Real.norm_of_nonneg (rareBesselWeight_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hG y) (rareBesselWeight_nonneg _ _)
  have hBound (t : ℝ) (ht : 0 < t) : (∫ y,‖F y t‖) ≤ Real.exp (-t)*C := by
    have hKer : Integrable (fun y : Coordinates 4 => euclideanHeat4 t (x-y)) :=
      ((rare_measurePreserving_sub_left x).integrable_comp
        (euclideanHeat4_measurable t).aestronglyMeasurable).2 (euclideanHeat4_integrable ht)
    refine (integral_mono_ae (hSec t ht).norm ((hKer.const_mul (Real.exp (-t))).mul_const C)
      (.of_forall fun y => ?_)).trans_eq ?_
    · change ‖rareBesselWeight (x-y) t*g y‖ ≤ rareBesselWeight (x-y) t*C
      rw [norm_mul,Real.norm_of_nonneg (rareBesselWeight_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hG y) (rareBesselWeight_nonneg _ _)
    · change (∫ y,(Real.exp (-t)*euclideanHeat4 t (x-y))*C) = _
      rw [integral_mul_const,integral_const_mul,
        integral_sub_left_eq_self (euclideanHeat4 t) volume x,euclideanHeat4_integral ht,mul_one]
  have hAE : ∀ᵐ t ∂ν, 0 < t := (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun _ h => h)
  have hFI : Integrable (Function.uncurry F) ((volume : Measure (Coordinates 4)).prod ν) := by
    refine (integrable_prod_iff' hMa.aestronglyMeasurable).2 ⟨hAE.mono hSec,?_⟩
    refine ((integrableOn_exp_neg_Ioi (0 : ℝ)).mul_const C).mono'
      (hMa.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable (hAE.mono fun t ht => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hBound t ht
  calc
    rareBesselConvolution g x = ∫ y,∫ t, F y t ∂ν := by
      apply integral_congr_ae
      have hY := (rare_measurePreserving_sub_left x).quasiMeasurePreserving.ae rareBesselKernel_ae_timeIntegral
      filter_upwards [hY] with y hy
      change rareBesselKernel (x-y)*g y = ∫ t,rareBesselWeight (x-y) t*g y ∂ν
      rw [integral_mul_const,hy]
    _ = ∫ t,(∫ y,F y t) ∂ν := integral_integral_swap hFI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hAE] with t ht
      change (∫ y,(Real.exp (-t)*euclideanHeat4 t (x-y))*g y) =
        Real.exp (-t)*rareScaledHeatFn t g x
      simp_rw [mul_assoc,integral_const_mul,rareEuclideanHeat_integral_scaled ht]

def RareWeakPDETest.laplacianTest (k : RareWeakPDETest) : RareWeakPDETest :=
  ⟨k.negativeLaplacian,by
    rw [← rareStrongNegLaplacian_eq_test k]
    exact (ContDiff.sum (fun i _ =>
      rareDirectionalDerivative_contDiff
        (rareDirectionalDerivative_contDiff k.smooth (Pi.single i (1 : ℝ))) (Pi.single i (1 : ℝ)))).neg,
    k.hasCompactSupport_negativeLaplacian⟩

theorem rareBesselConvolution_test_operator_eq (k : RareWeakPDETest) (x : Coordinates 4) :
    rareBesselConvolution (fun y => k.value y+k.negativeLaplacian y) x = k.value x := by
  obtain ⟨A,hA,hK⟩ := exists_rareWeakPDETest_bound k
  obtain ⟨B,hB,hL⟩ := exists_rareWeakPDETest_bound k.laplacianTest
  have hL' (y : Coordinates 4) : ‖k.negativeLaplacian y‖ ≤ B := hL y
  let g (y : Coordinates 4) := k.value y+k.negativeLaplacian y
  have hG : Measurable g := k.smooth.continuous.measurable.add k.continuous_negativeLaplacian.measurable
  have hGB (y : Coordinates 4) : ‖g y‖ ≤ A+B := (norm_add_le _ _).trans (add_le_add (hK y) (hL' y))
  rw [rareBesselConvolution_eq_timeIntegral hG hGB x]
  let f (t : ℝ) := Real.exp (-t)*rareScaledHeatFn t k.value x
  let f' (t : ℝ) := -(Real.exp (-t)*rareScaledHeatFn t g x)
  have hHeat0 : ContinuousAt (fun t => rareScaledHeatFn t k.value x) 0 := by
    change Tendsto (fun t => rareScaledHeatFn t k.value x) (𝓝 0) (𝓝 (rareScaledHeatFn 0 k.value x))
    have hVal : rareScaledHeatFn 0 k.value x = k.value x := by
      simp only [rareScaledHeatFn,Real.sqrt_zero,zero_smul,sub_zero,integral_mul_const,
        euclideanHeat4_integral zero_lt_one,one_mul]
    rw [hVal]
    exact tendsto_rareScaledHeatFn_zero k.value k.smooth.continuous hK x
  have hfcont : ContinuousWithinAt f (Ici 0) 0 :=
    ((Real.continuous_exp.comp continuous_neg).continuousAt.mul hHeat0).continuousWithinAt
  have hfTop : Tendsto f atTop (𝓝 0) := by
    have hNorm (t : ℝ) : ‖f t‖ ≤ Real.exp (-t)*A := by
      rw [show f t = Real.exp (-t)*rareScaledHeatFn t k.value x from rfl,norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (rareScaledHeatFn_bound t k.value hK x) (Real.exp_nonneg _)
    have hT : Tendsto (fun t : ℝ => Real.exp (-t)*A) atTop (𝓝 0) := by
      simpa only [zero_mul] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const A
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall hNorm) hT
  have hf'int : IntegrableOn f' (Ioi 0) := by
    have hMeas : Measurable f' :=
      ((Real.measurable_exp.comp measurable_id.neg).mul (measurable_rareScaledHeatFn_time hG x)).neg
    refine ((integrableOn_exp_neg_Ioi (0 : ℝ)).mul_const (A+B)).mono'
      hMeas.aestronglyMeasurable (.of_forall fun t => ?_)
    change ‖-(Real.exp (-t)*rareScaledHeatFn t g x)‖ ≤ Real.exp (-t)*(A+B)
    rw [norm_neg,norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (rareScaledHeatFn_bound t g hGB x) (Real.exp_nonneg _)
  have hAdd (t : ℝ) : rareScaledHeatFn t g x =
      rareScaledHeatFn t k.value x+rareScaledHeatFn t k.negativeLaplacian x := by
    have hInt {v : Coordinates 4 → ℝ} (hv : Measurable v) {M : ℝ} (hV : ∀ y, ‖v y‖ ≤ M) :
        Integrable (fun z => euclideanHeat4 1 z*v (x-Real.sqrt t • z)) := by
      refine ((euclideanHeat4_integrable zero_lt_one).mul_const M).mono'
        (((euclideanHeat4_measurable _).mul
          (hv.comp (measurable_const.sub (measurable_const.smul measurable_id)))).aestronglyMeasurable)
        (.of_forall fun z => ?_)
      rw [norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hV _) (euclideanHeat4_nonneg _ _)
    simp only [rareScaledHeatFn,g,mul_add]
    exact integral_add (hInt k.smooth.continuous.measurable hK)
      (hInt k.continuous_negativeLaplacian.measurable hL')
  have hDerivative (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt f (f' t) t := by
    have hi : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [id_eq,mul_neg,mul_one] using (hasDerivAt_id t).neg.exp
    convert hi.mul (rareScaledHeatFn_hasDerivAt_test k ht x) using 1
    rw [show f' t = -(Real.exp (-t)*rareScaledHeatFn t g x) from rfl,hAdd]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hfcont hDerivative hf'int hfTop
  have hF0 : f 0 = k.value x := by
    simp only [f,Real.sqrt_zero,zero_smul,sub_zero,neg_zero,Real.exp_zero,one_mul,
      rareScaledHeatFn,integral_mul_const,euclideanHeat4_integral zero_lt_one]
  rw [show (∫ t in Ioi (0 : ℝ),f' t) =
    -(∫ t in Ioi (0 : ℝ),Real.exp (-t)*rareScaledHeatFn t g x) from integral_neg _,zero_sub,hF0] at h
  exact neg_injective h

end FixedMass
