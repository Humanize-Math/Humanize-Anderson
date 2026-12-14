import FixedMass.PhysicalMarkedTimeCentering
import FixedMass.NonlinearRareSupportMoments

/-! A uniform tested tail transfers to an integrated increment via
the expected excess above the time-dependent threshold. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3700000 in
theorem measureReal_integral_abs_gt_of_pointwise_tail
    {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {ν : Measure Θ} [IsFiniteMeasure ν] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Θ × Ω → ℝ) (hA : Measurable A) (hAI : Integrable A (ν.prod P))
    (b : Θ → ℝ) (hb : Measurable b) (hb₀ : ∀ t, 0 ≤ b t) (hbI : Integrable b ν)
    {M ε τ : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hBound : ∀ᵐ t ∂ν, ∀ᵐ ω ∂P, |A (t,ω)| ≤ M)
    (hTail : ∀ᵐ t ∂ν, P.real {ω | b t < |A (t,ω)|} ≤ ε) :
    P.real {ω | (∫ t,b t ∂ν)+τ < |∫ t,A (t,ω) ∂ν|} ≤ ν.real univ*M*ε/τ := by
  let F (z : Θ × Ω) := max 0 (|A z|-b z.1)
  let E (ω : Ω) := ∫ t,F (t,ω) ∂ν
  have hF : Measurable F := measurable_const.max (hA.abs.sub (hb.comp measurable_fst))
  have hF₀ (z : Θ × Ω) : 0 ≤ F z := le_max_left _ _
  have hFA (z : Θ × Ω) : F z ≤ |A z| :=
    max_le (abs_nonneg _) (sub_le_self _ (hb₀ z.1))
  have hFI : Integrable F (ν.prod P) := hAI.norm.mono' hF.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hF₀ z),Real.norm_eq_abs]; exact hFA z)
  have hEI : Integrable E P := hFI.integral_prod_right
  have hEm : Measurable E := hF.stronglyMeasurable.integral_prod_left'.measurable
  have hE₀ (ω : Ω) : 0 ≤ E ω := integral_nonneg fun t => hF₀ (t,ω)
  have hInner : ∀ᵐ t ∂ν, (∫ ω,F (t,ω) ∂P) ≤ M*ε := by
    filter_upwards [hBound,hTail,hFI.prod_right_ae] with t hBt hTailt hFt
    let bad := {ω | b t < |A (t,ω)|}
    have hbad : MeasurableSet bad := measurableSet_lt measurable_const
      ((hA.comp (measurable_const.prodMk measurable_id)).abs)
    have hLe : ∀ᵐ ω ∂P, F (t,ω) ≤ bad.indicator (fun _ => M) ω := by
      filter_upwards [hBt] with ω hω
      by_cases hh : ω ∈ bad
      · rw [indicator_of_mem hh]
        exact (hFA (t,ω)).trans hω
      · rw [indicator_of_not_mem hh]
        have h : |A (t,ω)| ≤ b t := le_of_not_gt hh
        exact max_le le_rfl (sub_nonpos.mpr h)
    have hI : Integrable (bad.indicator (fun _ => M)) P := (integrable_const M).indicator hbad
    refine (integral_mono_ae hFt hI hLe).trans ?_
    rw [integral_indicator hbad,setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hTailt hM
  have hExp : (∫ ω,E ω ∂P) ≤ ν.real univ*M*ε := by
    dsimp only [E]
    rw [← integral_integral_swap hFI]
    refine (integral_mono_ae hFI.integral_prod_left (integrable_const (M*ε)) hInner).trans_eq ?_
    rw [integral_const,smul_eq_mul,mul_assoc]
  have hSum : ∀ᵐ ω ∂P, |∫ t,A (t,ω) ∂ν| ≤ (∫ t,b t ∂ν)+E ω := by
    filter_upwards [hAI.prod_left_ae,hFI.prod_left_ae] with ω hA' hF'
    calc
      _ ≤ ∫ t, |A (t,ω)| ∂ν := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => A (t,ω))
      _ ≤ ∫ t,b t+F (t,ω) ∂ν := integral_mono
        (by simpa only [Real.norm_eq_abs] using hA'.norm) (hbI.add hF') (fun t => by
          have h : |A (t,ω)|-b t ≤ F (t,ω) := le_max_right _ _
          linarith only [h])
      _ = _ := integral_add hbI hF'
  let bad := {ω | τ < E ω}
  have hBad : MeasurableSet bad := measurableSet_lt measurable_const hEm
  have hEvent : {ω | (∫ t,b t ∂ν)+τ < |∫ t,A (t,ω) ∂ν|} ≤ᵐ[P] bad := by
    filter_upwards [hSum] with ω hω hEvent
    change (∫ t,b t ∂ν)+τ < |∫ t,A (t,ω) ∂ν| at hEvent
    change τ < E ω
    linarith only [hω,hEvent]
  have hMarkov : τ*P.real bad ≤ ∫ ω,E ω ∂P := by
    have hLe (ω : Ω) : bad.indicator (fun _ => τ) ω ≤ E ω := by
      by_cases h : ω ∈ bad
      · rw [indicator_of_mem h]; exact (show τ < E ω from h).le
      · rw [indicator_of_not_mem h]; exact hE₀ ω
    have hI : Integrable (bad.indicator (fun _ => τ)) P := (integrable_const τ).indicator hBad
    have h := integral_mono hI hEI hLe
    rw [integral_indicator hBad,setIntegral_const,smul_eq_mul,mul_comm] at h
    exact h
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hEvent)).trans
    ((le_div_iff₀ hτ).2 (((mul_comm _ _).le.trans hMarkov).trans hExp))

end FixedMass
