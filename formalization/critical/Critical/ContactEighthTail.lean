import Critical.JointOffRoughGrid

/-! A single small threshold controls the 58th moment. Only
logarithmically separated endpoints require a probability estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option maxRecDepth 2200

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {C a w b L z z₁ t : ℝ} {ht : 0 < t} {V : Z → UnitTorusOperator}

private theorem power_cut {H : Set Z} (hh : MeasurableSet H)
    {f : Z → ℝ} (hc : 0 ≤ C) (hz : 0 ≤ z)
    (h : ∀ u, 0 ≤ f u ∧ f u ≤ C) (hl : ∀ u ∉ H, f u ≤ (1+C)*z) :
    (∫ u, f u^58 ∂μ) ≤ ((1+C)*z)^58 + μ.real H*C^58 := by
  have hi : Integrable (fun _ : Z => ((1+C)*z)^58) μ := integrable_const _
  have hj : Integrable (H.indicator fun _ : Z => C^58) μ :=
    (integrable_const _).indicator hh
  refine (integral_mono_of_nonneg (.of_forall fun u => pow_nonneg (h u).1 _)
    (hi.add hj) (.of_forall fun u => ?_)).trans_eq ?_
  · rw [Pi.add_apply]
    by_cases hu : u ∈ H
    · rw [Set.indicator_of_mem hu]
      exact (pow_le_pow_left₀ (h u).1 (h u).2 58).trans
        (le_add_of_nonneg_left (pow_nonneg (mul_nonneg (by positivity) hz) _))
    · rw [Set.indicator_of_not_mem hu,add_zero]
      exact pow_le_pow_left₀ (h u).1 (hl u hu) 58
  · rw [integral_add' hi hj,integral_const,measureReal_univ_eq_one,one_smul,
      integral_indicator hh,setIntegral_const,smul_eq_mul]

theorem near_moment (hw : 0 < w) (hc : 0 ≤ C) (hb : 0 < b) (hz : 0 < z)
    (h₁ : z ≤ z₁) (hm : ∀ f, Measurable (fun u => V u f))
    (hk : ∀ u, KernelCost ht w C b (V u))
    (hp : SmallPoints μ V ht w L z z₁ (1/b) a) (x v : UnitTorus) :
    (∫ u, (w^6*‖physicalHeatSmoothedKernel ht (V u) (x,v)‖)^58 ∂μ) ≤
      ((1+C)*z)^58 + Real.exp (-(a*L*z^2))*C^58 := by
  let f (u : Z) := w^6*‖physicalHeatSmoothedKernel ht (V u) (x,v)‖
  have hf (u) : 0 ≤ f u ∧ f u ≤ C := ⟨by unfold f; positivity,
    (hk u x v).trans (mul_le_of_le_one_right hc (edge_le_one hb hw _ _))⟩
  let H := {u | (1+C)*z < f u}
  have hh : MeasurableSet H := by
    have hm' : Measurable (fun u => physicalHeatSmoothedKernel ht (V u) (x,v)) :=
      (innerSL ℂ (physicalHeatVector ht x)).measurable.comp (hm _)
    exact measurableSet_lt measurable_const (measurable_const.mul hm'.norm)
  have he : μ.real H ≤ Real.exp (-(a*L*z^2)) := by
    by_cases h : dist x v/w ≤ 1/b*(1+|Real.log z|)
    · refine (measureReal_mono ?_).trans (hp z ⟨le_rfl,h₁⟩ x v h)
      intro u hu
      change (1+C)*z < f u at hu
      have hv : 1 ≤ (1+dist x v/w)^16 :=
        one_le_pow₀ (le_add_of_nonneg_right (by positivity))
      change 3*z/4 < w^6*(1+dist x v/w)^16*‖physicalHeatSmoothedKernel ht (V u) (x,v)‖
      rw [mul_right_comm]
      exact (lt_of_le_of_lt (by linarith only [hz,mul_nonneg hc hz.le]) hu).trans_le
        (le_mul_of_one_le_right (hf u).1 hv)
    · have h₀ : H = ∅ := by
        refine Set.Subset.antisymm ?_ (Set.empty_subset _)
        intro u hu
        have hv : edge b w x v ≤ z := by
          have hd := mul_le_mul_of_nonneg_left (not_le.mp h).le hb.le
          rw [← mul_assoc,mul_one_div_cancel hb.ne',one_mul] at hd
          rw [edge,← Real.le_log_iff_exp_le hz]
          linarith only [hd,neg_le_abs (Real.log z)]
        exact (not_lt.mpr ((hk u x v).trans
          (mul_le_mul (le_add_of_nonneg_left zero_le_one) hv (Real.exp_pos _).le
            (by positivity)))) hu
      rw [h₀,measureReal_empty]
      exact (Real.exp_pos _).le
  exact (power_cut hh hc hz.le hf (fun _ hu => le_of_not_gt hu)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (pow_nonneg hc 58)))

end Critical.Shield.Alarm.OffBall.Source
