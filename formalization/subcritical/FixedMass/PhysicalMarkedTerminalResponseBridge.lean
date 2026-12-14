import FixedMass.PhysicalTerminalConstantCovariance
import FixedMass.PhysicalMarkedMeanValid

/-! The terminal response used in the mixed Gaussian covariance is
the real part of the very same physical marked zero mode. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem cutoffTime_log_radius_ratio {r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) :
    cutoffTime r₀ (Real.log (r/r₀)) = r^2 := by
  have h : Real.exp (2*Real.log (r/r₀)) = (r/r₀)^2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (div_pos hr hr₀)]
  unfold cutoffTime
  rw [h,div_pow,mul_comm (r₀ ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ hr₀.ne')]

set_option maxHeartbeats 1300000 in
theorem integrable_physicalMarkedZeroMode_of_gapAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ)
    (A : ScreeningPotentialSection Ω)
    (hGap : ∀ᵐ p ∂P, physicalScreeningGapAt m hm hr δ (A.operator p)) :
    let e := torusOperatorMode 1 (0:Grid 4)
    let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
    Integrable (fun p => kernelPair (effectiveMarked K (A.operator p)) e e) P := by
  intro e K
  let c := δ/r^2
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos hr)
  let D := (1+A.bound*c⁻¹)^2
  have hM : Measurable (fun p => kernelPair (effectiveMarked K (A.operator p)) e e) :=
    measurable_kernelPair (fun f => (A.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst) e e
  have hB (p : Ω) (hp : physicalScreeningGapAt m hm hr δ (A.operator p)) :
      ‖effectiveMarked K (A.operator p)‖ ≤ D := by
    have h := (effective_fields_norm_le hm (pow_pos hr 2) hc (A.operator p) (A.operator_inner_symmetric p) hp).2
    exact h.trans (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_right (A.operator_norm_le p) (inv_nonneg.mpr hc.le)) _) _)
  exact (integrable_const (‖e‖*D*‖e‖)).mono' hM.aestronglyMeasurable
    (hGap.mono fun p hp => (kernelPair_norm_le _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB p hp) (norm_nonneg _)) (norm_nonneg _)))

set_option maxHeartbeats 1300000 in
theorem integral_physicalTerminalConstantMarked_eq_logZeroMode_re {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r r₀ δ : ℝ} (hm : 0 < m)
    (hr : 0 < r) (hr₀ : 0 < r₀) (hδ : 0 < δ) (A : ScreeningPotentialSection Ω)
    (hGap : ∀ᵐ p ∂P, physicalScreeningGapAt m hm hr δ (A.operator p)) :
    let e := torusOperatorMode 1 (0:Grid 4)
    (∫ p,physicalTerminalConstantMarked m (r^2) hm (pow_pos hr 2) A p ∂P) =
      (∫ p,kernelPair (effectiveMarked (cutoffGreenLog m hm r₀ (Real.log (r/r₀))) (A.operator p)) e e ∂P).re := by
  intro e
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  have hK : cutoffGreenLog m hm r₀ (Real.log (r/r₀)) = K := by
    rw [cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr₀ _)]
    have hTime {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (h : t=u) : cutoffGreen m t hm ht = cutoffGreen m u hm hu := by
      subst u
      rfl
    exact hTime (cutoffTime_pos hr₀ _) (pow_pos hr 2) (cutoffTime_log_radius_ratio hr hr₀)
  rw [hK]
  exact Complex.reCLM.integral_comp_comm (integrable_physicalMarkedZeroMode_of_gapAt P hm hr hδ A hGap)

theorem tendsto_physicalTerminalConstantMarked_of_logZeroMode
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ B strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius)
    (r r₀ counterterm : ℝ → ℝ) (hr : ∀ ε, 0 < r ε) :
    let A (ε : ℝ) := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let e := torusOperatorMode 1 (0:Grid 4)
    (∀ᶠ ε in cutoffFilter, 0 < r₀ ε ∧
      ∀ᵐ p ∂μ ε, physicalScreeningGapAt m hm (hr ε) δ ((A ε).operator p)) →
    Tendsto (fun ε =>
      ∫ p,kernelPair (effectiveMarked (cutoffGreenLog m hm (r₀ ε) (Real.log (r ε/r₀ ε)))
        ((A ε).operator p)) e e ∂μ ε) cutoffFilter (𝓝 ((responseFlow strength 1:ℝ):ℂ)) →
    Tendsto (fun ε => ∫ p,physicalTerminalConstantMarked m (r ε^2) hm (pow_pos (hr ε) 2) (A ε) p ∂μ ε)
      cutoffFilter (𝓝 (responseFlow strength 1)) := by
  intro A μ e hGap hLim
  have h := (Complex.continuous_re.tendsto ((responseFlow strength 1:ℝ):ℂ)).comp hLim
  have h' : Tendsto (fun ε =>
      (∫ p,kernelPair (effectiveMarked (cutoffGreenLog m hm (r₀ ε) (Real.log (r ε/r₀ ε)))
        ((A ε).operator p)) e e ∂μ ε).re) cutoffFilter (𝓝 (responseFlow strength 1)) := by
    simpa only [Function.comp_apply,Complex.ofReal_re] using h
  refine h'.congr' ?_
  filter_upwards [hGap] with ε hε
  exact (integral_physicalTerminalConstantMarked_eq_logZeroMode_re
    (μ ε) hm (hr ε) hε.1 hδ (A ε) hε.2).symm

end FixedMass
