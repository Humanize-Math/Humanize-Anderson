import PaperAlignment.RealFiniteLayer

/-! The two pieces can be transposed separately, including the unbounded tail. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

namespace Layer
variable {a u : ℝ}

theorem left_both (ha : 0 < a) :
    Integrable (Function.uncurry (left a))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioi 0))) := by
  refine nonnegative_product ?_ ?_ ?_
  · unfold Function.uncurry left
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_snd)
      (by fun_prop) measurable_const
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine ⟨left_int a t, fun u => ?_⟩
    have := ht.1
    unfold left
    split <;> positivity
  have hc : IntegrableOn (fun _ => a⁻¹) (Ioc (0:ℝ) 1) :=
    integrableOn_const.mpr (.inr (by simp))
  have hi : IntegrableOn (localHeat a) (Ioc 0 1) := by
    refine Integrable.mono' hc (Measurable.aestronglyMeasurable (by unfold localHeat; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ localHeat a t from div_nonneg (Real.exp_pos _).le ht.1.le)]
    exact left_bound ha ht.1
  apply Integrable.congr hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (left_slice ha ht.1).symm

theorem right_both (ha : 0 < a) :
    Integrable (Function.uncurry (right a))
      ((volume.restrict (Ioi 1)).prod (volume.restrict (Ioi 0))) := by
  refine nonnegative_product ?_ ?_ ?_
  · unfold Function.uncurry right left
    exact Measurable.sub (by fun_prop) (Measurable.ite
      (measurableSet_lt (by fun_prop) measurable_snd) (by fun_prop) measurable_const)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine ⟨(exp_int t).sub (left_int a t), fun u => ?_⟩
    have hp : 0 < t := zero_lt_one.trans ht
    unfold right left
    split
    · exact sub_nonneg.mpr le_rfl
    · rw [sub_zero]; positivity
  have hr : Integrable (fun t : ℝ => t^(-2:ℝ)) (volume.restrict (Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hi : IntegrableOn (fun t => t⁻¹ - localHeat a t) (Ioi 1) := by
    refine (hr.const_mul a).mono' (Measurable.aestronglyMeasurable (by unfold localHeat; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := zero_lt_one.trans ht
    have he : localHeat a t ≤ t⁻¹ := by
      rw [localHeat,← one_div t]
      exact div_le_div_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) hp.le
    rw [Real.norm_of_nonneg (sub_nonneg.mpr he)]
    exact right_bound a hp
  apply Integrable.congr hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (right_slice ha (zero_lt_one.trans ht)).symm
end Layer

end Critical.TwoLoop.Return.FinitePart
end
