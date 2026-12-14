import FixedMass.RareBesselSmoothGain
import FixedMass.RareBesselLp
import FixedMass.RareApproximateIdentity
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Positive compact mollification extends the Sobolev Bessel estimate
from smooth compact sources to bounded measurable supported sources. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators Convolution ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def rareBesselGainConstant (r : ℝ) : ℝ := r^2/(4*(r-1))/Real.sqrt sobolevSq

theorem rareBesselGainConstant_nonneg {r : ℝ} (hr : 1 < r) : 0 ≤ rareBesselGainConstant r := by
  unfold rareBesselGainConstant
  exact div_nonneg (div_nonneg (sq_nonneg r) (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.le)))
    (Real.sqrt_nonneg _)

private theorem eLpNorm_rare_positive_compact_test_bessel
    (hSobolev : TalentiSharpSobolev4) (k : RareWeakPDETest) (hk₀ : ∀ x, 0 ≤ k.value x)
    {r s b : ℝ} (hr : 1 < r) (hr₂ : r ≤ 2) (hs : s.HolderConjugate b)
    (hExp : (r-1)*b = 2*r) :
    eLpNorm (rareBesselConvolution k.value) (ENNReal.ofReal (2*r)) volume ≤
      ENNReal.ofReal (rareBesselGainConstant r)*eLpNorm k.value (ENNReal.ofReal s) volume := by
  have hS : 0 < Real.sqrt sobolevSq := Real.sqrt_pos.2 (by dsimp only [sobolevSq]; positivity)
  have h := rare_smooth_positive_bessel_gain hSobolev k hk₀ hr hr₂ hs hExp hS
  let v := rareBesselConvolution k.value
  have hv := rareBesselConvolution_contDiff k.smooth k.compact
  have hv₀ (x : Coordinates 4) : 0 ≤ v x := rareBesselConvolution_nonneg hk₀ x
  have hv₂ := rareBesselConvolution_test_memLp_two k.smooth.continuous k.compact
  obtain ⟨R,hR,hK⟩ := exists_rareWeakPDETest_bound k
  have hq : 0 < 2*r := by positivity
  have hq₀ : ENNReal.ofReal (2*r) ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hs₀ : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs.pos).ne'
  have hKp : MemLp k.value (ENNReal.ofReal s) volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
  have hvq : MemLp v (ENNReal.ofReal (2*r)) volume := by
    apply (integrable_norm_rpow_iff hv.continuous.aestronglyMeasurable hq₀ ENNReal.ofReal_ne_top).mp
    have hI := integrable_rpow_of_bounded_nonneg_L2 hv₂ hv₀ (by linarith only [hR] : 0 < R+1)
      (fun x => ((le_abs_self (v x)).trans_eq (Real.norm_eq_abs _).symm).trans
        ((rareBesselConvolution_bound hK x).trans (by linarith)))
      (by linarith only [hr] : 2 ≤ 2*r)
    rw [ENNReal.toReal_ofReal hq.le]
    exact hI.congr (.of_forall fun x => congrArg (· ^ (2*r)) (Real.norm_of_nonneg (hv₀ x)).symm)
  change eLpNorm v _ volume ≤ _
  rw [MemLp.eLpNorm_eq_integral_rpow_norm hq₀ ENNReal.ofReal_ne_top hvq,
    MemLp.eLpNorm_eq_integral_rpow_norm hs₀ ENNReal.ofReal_ne_top hKp,
    ← ENNReal.ofReal_mul (rareBesselGainConstant_nonneg hr)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [ENNReal.toReal_ofReal hq.le,ENNReal.toReal_ofReal hs.pos.le,Real.norm_of_nonneg (hv₀ _),
    Real.norm_of_nonneg (hk₀ _),one_div,rareBesselGainConstant,v] using h

private theorem rareMollifier_zero_of_one_lt_norm (n : ℕ) {x : Coordinates 4} (hx : 1 < ‖x‖) :
    rareMollifier n x = 0 := by
  by_contra hn
  have hm : x ∈ support (rareMollifier n) := hn
  rw [rareMollifier,(rareMollifierBump n).support_normed_eq,mem_ball,dist_zero_right] at hm
  change ‖x‖ < ((n : ℝ)+1)⁻¹ at hm
  exact (not_lt_of_ge hx.le) (hm.trans_le (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))))

theorem rare_positive_compact_mollified_source
    {f : Coordinates 4 → ℝ} (hf : LocallyIntegrable f volume)
    {R M : ℝ} (_hM : 0 ≤ M) (hF₀ : ∀ x, 0 ≤ f x) (hFB : ∀ x, f x ≤ M)
    (hFS : ∀ x, R < ‖x‖ → f x = 0) (n : ℕ) :
    ∃ k : RareWeakPDETest, k.value = rareMollify (rareMollifier n) f ∧
      (∀ x, 0 ≤ k.value x) ∧ (∀ x, k.value x ≤ M) ∧
      (∀ x, R+1 < ‖x‖ → k.value x = 0) := by
  let g := rareMollify (rareMollifier n) f
  have hg := continuousDiff_rareMollify (rareMollifier_contDiff n) (rareMollifier_hasCompactSupport n) hf
  have hZero (x : Coordinates 4) (hx : R+1 < ‖x‖) : g x = 0 := by
    unfold g rareMollify
    have hPoint (y : Coordinates 4) : f y*rareMollifier n (x-y) = 0 := by
      by_cases hy : R < ‖y‖
      · rw [hFS y hy,zero_mul]
      · have hTri : ‖x‖ ≤ ‖x-y‖+‖y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x-y) y
        rw [rareMollifier_zero_of_one_lt_norm n (by linarith only [hx,hTri,le_of_not_gt hy]),mul_zero]
    simp only [hPoint,integral_zero]
  have hC : HasCompactSupport g := by
    refine (isCompact_closedBall (0 : Coordinates 4) (R+1)).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ isClosed_closedBall)
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_contra hn
    exact hx (hZero x (lt_of_not_ge hn))
  refine ⟨⟨g,hg,hC⟩,rfl,fun x => integral_nonneg (fun y => mul_nonneg (hF₀ y) (rareMollifier_nonneg _ _)),
    fun x => ?_,hZero⟩
  have hRow := integral_rareMollify_integrable (rareMollifier_contDiff n).continuous
    (rareMollifier_hasCompactSupport n) hf x
  have hKernel := integral_rareMollify_integrable (rareMollifier_contDiff n).continuous
    (rareMollifier_hasCompactSupport n) (locallyIntegrable_const M) x
  refine (integral_mono_ae hRow hKernel (.of_forall fun y => ?_)).trans_eq ?_
  · exact mul_le_mul_of_nonneg_right (hFB y) (rareMollifier_nonneg n (x-y))
  · rw [integral_const_mul,rareMollifier_translated_mass,mul_one]

theorem eLpNorm_rare_positive_bounded_compact_bessel
    (hSobolev : TalentiSharpSobolev4) {f : Coordinates 4 → ℝ} (_hf : AEStronglyMeasurable f volume)
    (hfLoc : LocallyIntegrable f volume)
    {R M : ℝ} (hM : 0 ≤ M) (hF₀ : ∀ x, 0 ≤ f x) (hFB : ∀ x, f x ≤ M)
    (hFS : ∀ x, R < ‖x‖ → f x = 0)
    {r s b : ℝ} (hr : 1 < r) (hr₂ : r ≤ 2) (hs : s.HolderConjugate b) (hExp : (r-1)*b = 2*r)
    (hfLp : MemLp f (ENNReal.ofReal s) volume) :
    eLpNorm (rareBesselConvolution f) (ENNReal.ofReal (2*r)) volume ≤
      ENNReal.ofReal (rareBesselGainConstant r)*eLpNorm f (ENNReal.ofReal s) volume := by
  choose k hK h₀ hB hKZero using fun n =>
    rare_positive_compact_mollified_source hfLoc hM hF₀ hFB hFS n
  have hae : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => (k n).value x) atTop (𝓝 (f x)) := by
    simpa only [hK] using rareMollify_ae_tendsto f hfLoc
  have hJ (x : Coordinates 4) : Tendsto (fun n => rareBesselConvolution (k n).value x)
      atTop (𝓝 (rareBesselConvolution f x)) := by
    unfold rareBesselConvolution
    refine tendsto_integral_filter_of_dominated_convergence (fun y => rareBesselKernel (x-y)*M)
      (.of_forall fun n => ((measurable_rareBesselKernel.comp (measurable_const.sub measurable_id)).mul
        (k n).smooth.continuous.measurable).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun y => ?_)
      ((rareBesselKernel_integrable_sub_left x).mul_const M)
      (hae.mono fun y hy => hy.const_mul (rareBesselKernel (x-y)))
    rw [Real.norm_of_nonneg (mul_nonneg (rareBesselKernel_nonneg _) (h₀ n y))]
    exact mul_le_mul_of_nonneg_left (hB n y) (rareBesselKernel_nonneg _)
  have hOut := Lp.eLpNorm_lim_le_liminf_eLpNorm
    (p := ENNReal.ofReal (2*r)) (μ := (volume : Measure (Coordinates 4)))
    (fun n => (rareBesselConvolution_contDiff (k n).smooth (k n).compact).continuous.aestronglyMeasurable)
    (rareBesselConvolution f) (.of_forall hJ)
  let S := closedBall (0 : Coordinates 4) (R+1)
  have hInt : Integrable (S.indicator (fun _ : Coordinates 4 => M^s)) := by
    apply (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
    exact integrableOn_const.mpr (Or.inr (measure_closedBall_lt_top (μ := volume)))
  have hI : Tendsto (fun n => ∫ x,((k n).value x)^s) atTop (𝓝 (∫ x,(f x)^s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (S.indicator (fun _ : Coordinates 4 => M^s))
      (.of_forall fun n => ((Real.continuous_rpow_const hs.pos.le).comp
        (k n).smooth.continuous).aestronglyMeasurable) (.of_forall fun n => .of_forall fun x => ?_) hInt
      (hae.mono fun x hx => ((Real.continuous_rpow_const hs.pos.le).continuousAt.tendsto.comp hx))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h₀ n x) _)]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact Real.rpow_le_rpow (h₀ n x) (hB n x) hs.pos.le
    · have hNeg : R+1 < ‖x‖ := by
        simpa only [S,mem_closedBall,dist_zero_right,not_le] using hx
      rw [indicator_of_not_mem hx,hKZero n x hNeg,Real.zero_rpow hs.pos.ne']
  have hNormRewrite (g : Coordinates 4 → ℝ) (hg : MemLp g (ENNReal.ofReal s) volume) (hg₀ : ∀ x, 0 ≤ g x) :
      eLpNorm g (ENNReal.ofReal s) volume = ENNReal.ofReal ((∫ x,(g x)^s)^s⁻¹) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hs.pos).ne' ENNReal.ofReal_ne_top hg]
    simp only [ENNReal.toReal_ofReal hs.pos.le,Real.norm_of_nonneg (hg₀ _)]
  have hNL : Tendsto (fun n => eLpNorm (k n).value (ENNReal.ofReal s) volume) atTop
      (𝓝 (eLpNorm f (ENNReal.ofReal s) volume)) := by
    have hNormN (n : ℕ) := hNormRewrite (k n).value
      ((k n).smooth.continuous.memLp_of_hasCompactSupport (k n).compact) (h₀ n)
    simp_rw [hNormN]
    rw [hNormRewrite f hfLp hF₀]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((Real.continuous_rpow_const (inv_nonneg.mpr hs.pos.le)).continuousAt.tendsto.comp hI))
  refine hOut.trans ?_
  have hlim := (ENNReal.continuous_const_mul
    (a := ENNReal.ofReal (rareBesselGainConstant r)) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hNL
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (.of_forall fun n =>
    eLpNorm_rare_positive_compact_test_bessel hSobolev (k n) (h₀ n) hr hr₂ hs hExp)

end FixedMass
