import PAM4D.PhysicalWilsonStochasticCumulant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental theorem across the two physical Wilson clock branches
-/

open Function Filter MeasureTheory Set intervalIntegral
open scoped Topology

noncomputable section
namespace PAM4D

theorem wilsonHeatTime_measurable (ε ρ γ : ℝ) : Measurable (wilsonHeatTime ε ρ γ) := by
  have hA : Measurable (fun x : ℝ ↦ ε ^ 2 * Real.exp (2 * x)) :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hB : Measurable (fun x : ℝ ↦ -2 * Real.log ((wilsonFullEnd ε ρ γ - x) / (2 * γ))) :=
    measurable_const.mul (Real.measurable_log.comp ((measurable_const.sub measurable_id).div_const _))
  exact Measurable.ite measurableSet_Iic hA hB

theorem wilsonClockJacobian_measurable (ρ γ : ℝ) : Measurable (wilsonClockJacobian ρ γ) := by
  have hA : Measurable (fun x : ℝ ↦ 2 * x) := measurable_const.mul measurable_id
  have hB : Measurable (fun x : ℝ ↦ γ⁻¹ * Real.exp (x / 2)) :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_id.div_const _))
  exact Measurable.ite measurableSet_Iic hA hB

private theorem wilsonClockJacobian_head {ε ρ γ x : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hx : x ≤ wilsonShortEnd ε ρ) :
    wilsonClockJacobian ρ γ (wilsonHeatTime ε ρ γ x) = 2 * (ε ^ 2 * Real.exp (2 * x)) := by
  have hEnd : ε * Real.exp (wilsonShortEnd ε ρ) = ρ := by
    rw [wilsonShortEnd, Real.exp_log (div_pos hρ hε), mul_div_cancel₀ _ hε.ne']
  have hR : ε * Real.exp x ≤ ρ := hEnd ▸
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hε.le
  have hSq : ε ^ 2 * Real.exp (2 * x) ≤ ρ ^ 2 := by
    rw [show ε ^ 2 * Real.exp (2 * x) = (ε * Real.exp x) ^ 2 by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (by positivity) hR 2
  rw [wilsonHeatTime, if_pos hx, wilsonClockJacobian, if_pos hSq]

private theorem wilsonHeatTime_at_shortEnd {ε ρ γ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    wilsonHeatTime ε ρ γ (wilsonShortEnd ε ρ) = ρ ^ 2 := by
  rw [wilsonHeatTime, if_pos le_rfl,
    show ε ^ 2 * Real.exp (2 * wilsonShortEnd ε ρ) = (ε * Real.exp (wilsonShortEnd ε ρ)) ^ 2 by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num, wilsonShortEnd,
    Real.exp_log (div_pos hρ hε), mul_div_cancel₀ _ hε.ne']

private theorem wilsonTailTime_at_shortEnd {ε ρ γ : ℝ} (hγ : 0 < γ) :
    -2 * Real.log ((wilsonFullEnd ε ρ γ - wilsonShortEnd ε ρ) / (2 * γ)) = ρ ^ 2 := by
  unfold wilsonFullEnd
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity : 2 * γ ≠ 0), Real.log_exp]
  ring

set_option maxHeartbeats 600000 in
/-- Integrate a positive-heat-time derivative through the actual Wilson
clock. An interval crossing the joining time is split at that time, where
both heat-time formulas have the same value. -/
theorem wilsonClock_integral_derivative {ε ρ γ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hγ : 0 < γ) (hερ : ε ≤ ρ) (ht₀ : 0 ≤ t) (ht : t < wilsonFullEnd ε ρ γ)
    (F D : ℝ → ℂ) (hD : ContinuousOn D (Ioi 0))
    (hDeriv : ∀ s > 0, HasDerivAt F (D s) s) :
    (∫ x in (0 : ℝ)..t, wilsonClockJacobian ρ γ (wilsonHeatTime ε ρ γ x) • D (wilsonHeatTime ε ρ γ x)) =
      F (wilsonHeatTime ε ρ γ t) - F (wilsonHeatTime ε ρ γ 0) := by
  let c := wilsonShortEnd ε ρ
  let T₀ := wilsonFullEnd ε ρ γ
  let Φ := wilsonHeatTime ε ρ γ
  let j (x : ℝ) := wilsonClockJacobian ρ γ (Φ x) • D (Φ x)
  let A (x : ℝ) := ε ^ 2 * Real.exp (2 * x)
  let B (x : ℝ) := -2 * Real.log ((T₀ - x) / (2 * γ))
  have hC : 0 ≤ c := Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa using hερ))
  have hcT : c < T₀ := lt_add_of_pos_right _ (by positivity)
  have hF : ContinuousOn F (Ioi 0) := fun x hx ↦ (hDeriv x hx).continuousAt.continuousWithinAt
  have hACont : Continuous A := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hApos (x : ℝ) : 0 < A x := by dsimp [A]; positivity
  have hAeq {x : ℝ} (hx : x ≤ c) : Φ x = A x := if_pos hx
  have hBpos (x : ℝ) (hx : x ∈ Icc c t) : 0 < B x := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst x
      change 0 < -2 * Real.log ((wilsonFullEnd ε ρ γ - wilsonShortEnd ε ρ) / (2 * γ))
      rw [wilsonTailTime_at_shortEnd hγ]
      positivity
    · have h' : wilsonShortEnd ε ρ < x := h
      have hCut := wilsonHeatTime_tail_gt hγ h' (hx.2.trans_lt ht)
      rw [wilsonHeatTime, if_neg (not_le_of_gt h')] at hCut
      exact (sq_nonneg ρ).trans_lt hCut
  have hBeq (x : ℝ) (hx : c ≤ x) : Φ x = B x := by
    rcases eq_or_lt_of_le hx with h | h
    · subst x
      exact (wilsonHeatTime_at_shortEnd hε hρ).trans (wilsonTailTime_at_shortEnd hγ).symm
    · exact if_neg (not_le_of_gt h)
  have hHead (b : ℝ) (hb₀ : 0 ≤ b) (hb : b ≤ c) :
      (∫ x in (0 : ℝ)..b, j x) = F (Φ b) - F (Φ 0) ∧ IntervalIntegrable j volume 0 b := by
    let d (x : ℝ) := (2 * A x) • D (A x)
    have hCont : ContinuousOn d (Icc 0 b) :=
      (continuous_const.mul hACont).continuousOn.smul (hD.comp hACont.continuousOn (fun x _ ↦ hApos x))
    have hInt : IntervalIntegrable d volume 0 b := hCont.intervalIntegrable_of_Icc hb₀
    have hEq : EqOn j d (Ioc 0 b) := fun x hx ↦ by
      change wilsonClockJacobian ρ γ (Φ x) • D (Φ x) = (2 * A x) • D (A x)
      rw [wilsonClockJacobian_head hε hρ (hx.2.trans hb), hAeq (hx.2.trans hb)]
    have hInt' : IntervalIntegrable j volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb₀]
      exact hInt.1.congr_fun hEq.symm measurableSet_Ioc
    refine ⟨?_, hInt'⟩
    have hPathC : ContinuousOn (fun x ↦ F (Φ x)) (Icc 0 b) :=
      (hF.comp hACont.continuousOn (fun x _ ↦ hApos x)).congr (fun _ hx ↦ congrArg F (hAeq (hx.2.trans hb)))
    apply integral_eq_sub_of_hasDerivAt_of_le hb₀ hPathC _ hInt'
    intro x hx
    have hxt : x < T₀ := (hx.2.trans_le hb).trans hcT
    exact hasDerivAt_wilsonClock hε hρ hγ hxt (ne_of_lt (hx.2.trans_le hb))
      (hDeriv _ (wilsonHeatTime_pos hε hγ hxt))
  by_cases hHeadOnly : t ≤ c
  · exact (hHead t ht₀ hHeadOnly).1
  have hct : c < t := lt_of_not_ge hHeadOnly
  let d (x : ℝ) := (γ⁻¹ * Real.exp (B x / 2)) • D (B x)
  have hBCont : ContinuousOn B (Icc c t) := by
    have hInner : Continuous (fun x : ℝ ↦ (T₀ - x) / (2 * γ)) := (continuous_const.sub continuous_id).div_const _
    exact continuousOn_const.mul (hInner.continuousOn.log (fun x hx ↦
      (div_pos (sub_pos.mpr (hx.2.trans_lt ht)) (by positivity : 0 < 2 * γ)).ne'))
  have hDCont : ContinuousOn d (Icc c t) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (hBCont.div_const 2))).smul (hD.comp hBCont hBpos)
  have hEq : EqOn j d (Ioc c t) := by
    intro x hx
    have hs := wilsonHeatTime_tail_gt hγ hx.1 (hx.2.trans_lt ht)
    simp only [j, d, Φ, wilsonClockJacobian, if_neg (not_le_of_gt hs)]
    change (γ⁻¹ * Real.exp (Φ x / 2)) • D (Φ x) = _
    rw [hBeq x hx.1.le]
  have hInt : IntervalIntegrable j volume c t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hct.le]
    exact (hDCont.intervalIntegrable_of_Icc (μ := volume) hct.le).1.congr_fun hEq.symm measurableSet_Ioc
  have hPathC : ContinuousOn (fun x ↦ F (Φ x)) (Icc c t) :=
    (hF.comp hBCont hBpos).congr (fun _ hx ↦ congrArg F (hBeq _ hx.1))
  have hTail : (∫ x in c..t, j x) = F (Φ t) - F (Φ c) := by
    apply integral_eq_sub_of_hasDerivAt_of_le hct.le hPathC _ hInt
    intro x hx
    have hxt : x < T₀ := hx.2.trans ht
    exact hasDerivAt_wilsonClock hε hρ hγ hxt (ne_of_gt hx.1)
      (hDeriv _ (wilsonHeatTime_pos hε hγ hxt))
  obtain ⟨hFirst, hFirstInt⟩ := hHead c hC le_rfl
  change (∫ x in (0 : ℝ)..t, j x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hFirstInt hInt, hFirst, hTail]
  abel

end PAM4D
