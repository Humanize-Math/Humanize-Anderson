import FixedMass.PhysicalMarkedTimeLp
import FixedMass.CoreStripCellAssembly
import FixedMass.CumulantClockDecayIntegral

/-! Centering commutes with the time integral on each physical segment.
The matching exponential clock weighs the segment's contribution. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem eLpNorm_centered_interval_le_clock {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a b T D B : ℝ} (hab : a ≤ b) (hbT : b ≤ T)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (F : Ω → ℝ → ℝ) (hF : Measurable (uncurry F))
    (hBound : ∀ᵐ ω ∂P, ∀ s ∈ Ioc a b, ‖F ω s‖ ≤ D) {p : ℕ} (hp : 0 < p)
    (hMom : ∀ s ∈ Ioc a b, eLpNorm (centeredKernelStatistic P (fun ω => F ω s)) p P ≤
      ENNReal.ofReal (B*Real.exp (-(2*(T-s))))) :
    eLpNorm (centeredKernelStatistic P (fun ω => ∫ s in a..b,F ω s)) p P ≤
      ENNReal.ofReal ((∫ s in a..b,Real.exp (-(2*(T-s))))*B) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  letI : IsFiniteMeasure ν := ⟨by
    change (volume : Measure ℝ).restrict (Ioc a b) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ := volume))⟩
  let G (ω : Ω) (s : ℝ) := (Ioc a b).indicator (F ω) s
  have hGm : Measurable (uncurry G) :=
    hF.indicator (measurable_snd measurableSet_Ioc)
  have hG : ∀ᵐ ω ∂P, ∀ s, ‖G ω s‖ ≤ D := hBound.mono fun ω hω s => by
    by_cases hs : s ∈ Ioc a b
    · simpa only [G, indicator_of_mem hs] using hω s hs
    · simpa only [G, indicator_of_not_mem hs, norm_zero] using hD
  have hGI : Integrable (uncurry G) (P.prod ν) := (integrable_const D).mono'
    hGm.aestronglyMeasurable (by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hG] with w hw
      exact hw w.2)
  have hEq (ω : Ω) : (∫ s,G ω s ∂ν) = ∫ s in a..b,F ω s := by
    rw [intervalIntegral.integral_of_le hab]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact indicator_of_mem hs _
  let M (s : ℝ) := ∫ ω,G ω s ∂P
  have hM : Measurable M := by
    have hSwap : Measurable (fun z : ℝ × Ω => G z.2 z.1) := hGm.comp measurable_swap
    exact hSwap.stronglyMeasurable.integral_prod_right'.measurable
  have hMI : Integrable M ν := hGI.integral_prod_right
  have hMB (s : ℝ) : ‖M s‖ ≤ D := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => G ω s) (hG.mono fun ω hω => hω s)
    simpa only [M,measureReal_univ_eq_one,mul_one] using h
  let C (ω : Ω) (s : ℝ) := G ω s-M s
  have hCm : Measurable (uncurry C) := hGm.sub (hM.comp measurable_snd)
  let w (s : ℝ) := Real.exp (-(2*(T-s)))
  have hw : Continuous w := Real.continuous_exp.comp
    ((continuous_const.mul (continuous_const.sub continuous_id)).neg)
  have hwI : Integrable w ν := (hw.intervalIntegrable a b).1
  have hwB : ∀ᵐ ω ∂P, ∀ s, ‖C ω s‖ ≤ (2*D*Real.exp (2*(T-a)))*w s := hG.mono fun ω hω s => by
    by_cases hs : s ∈ Ioc a b
    · have hExp : 1 ≤ Real.exp (2*(T-a))*w s := by
        rw [show w s = Real.exp (-(2*(T-s))) from rfl,← Real.exp_add,← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith only [hs.1])
      calc
        _ ≤ D+D := (norm_sub_le _ _).trans (add_le_add (hω s) (hMB s))
        _ = 2*D*1 := by ring
        _ ≤ 2*D*(Real.exp (2*(T-a))*w s) := mul_le_mul_of_nonneg_left hExp (by positivity)
        _ = _ := by ring
    · have hS (v : Ω) : G v s = 0 := indicator_of_not_mem hs _
      simp only [C,M,hS,integral_zero,sub_zero,norm_zero]
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have hMom' (s : ℝ) : eLpNorm (fun ω => C ω s) p P ≤ ENNReal.ofReal (B*w s) := by
    by_cases hs : s ∈ Ioc a b
    · simpa only [C,M,G,indicator_of_mem hs,centeredKernelStatistic,w] using hMom s hs
    · simp [C,M,G,indicator_of_not_mem hs]
  have h := eLpNorm_integral_le_integral_weight P ν C hCm w hw.measurable (fun _ => Real.exp_pos _) hwI hB hwB hp hMom'
  have hCE : (fun ω => ∫ s,C ω s ∂ν) =ᵐ[P]
      centeredKernelStatistic P (fun ω => ∫ s in a..b,F ω s) := hG.mono fun ω hω => by
    have hI : Integrable (G ω) ν := (integrable_const D).mono'
      (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (.of_forall hω)
    dsimp only [C,centeredKernelStatistic]
    rw [integral_sub hI hMI, hEq, ← integral_integral_swap hGI]
    simp only [hEq]
  rw [eLpNorm_congr_ae hCE] at h
  simpa only [intervalIntegral.integral_of_le hab] using h

theorem integral_Ioc_marked_clock_le_half {a b T : ℝ} (hab : a ≤ b) (hbT : b ≤ T) :
    (∫ s in a..b,Real.exp (-(2*(T-s)))) ≤ 1/2 := by
  have hI : IntervalIntegrable (fun s : ℝ => Real.exp (-(2*(T-s)))) volume a b := by
    apply Continuous.intervalIntegrable
    exact Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).neg)
  have hPos : 0 ≤ ∫ s in a..b,Real.exp (-(2*(T-s))) := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonneg (fun _ => (Real.exp_pos _).le)
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/2)).1
  rw [intervalIntegral.integral_of_le hab,ofReal_integral_eq_lintegral_ofReal hI.1 (.of_forall fun _ => (Real.exp_pos _).le)]
  simpa only [one_mul,neg_mul] using lintegral_Ioc_clock_exp_le hab hbT (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) ≤ 1)

end FixedMass
