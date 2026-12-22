import PaperAlignment.FiniteFourierSlice
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Product integrability, and an O(1/T) remainder on the unbounded window. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass
open scoped Topology
set_option maxHeartbeats 420000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) (p : X) {t : ℝ}

local notation "P" => ℝ × X
variable {T : ℝ}

theorem lo_integrable (hT : 1 ≤ T) :
    Integrable (fun z => lo m z * Real.exp (-rad z /4)) (loMeasure T) := by
  let f (z : P) := lo m z * Real.exp (-rad z /4)
  have hf : Measurable f := (lo_measurable m).mul
    ((rad_measurable.neg.div measurable_const).exp)
  unfold loMeasure
  refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold f
    simp_rw [damped]
    exact lo_slice_int m t (div_pos ht.1 (by norm_num))
  let C := Real.pi^2 * (blend m).bound * (4*Real.pi)^2
  have hh : IntegrableOn (fun _ => C*T) (Ioc (0:ℝ) T) :=
    integrableOn_const.mpr (.inr (by simp))
  refine Integrable.mono' hh (hf.norm.stronglyMeasurable.integral_prod_right'
    (ν:=volume)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hn := density_bound (blend m)
  exact (lo_slice_bound m ht.1).trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))

theorem hi_integrable (hT : 1 ≤ T) :
    Integrable (fun z => hi m z * Real.exp (-rad z /4)) (hiMeasure T) := by
  let f (z : P) := hi m z * Real.exp (-rad z /4)
  have hf : Measurable f := (hi_measurable m).mul
    ((rad_measurable.neg.div measurable_const).exp)
  have ht := zero_lt_one.trans_le hT
  unfold hiMeasure
  refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hu
    unfold f
    simp_rw [damped]
    exact hi_slice_int m t (div_pos (ht.trans hu) (by norm_num))
  have hh := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ht
  refine ((show Integrable (fun t : ℝ => t^(-2:ℝ)) (volume.restrict (Ioi T)) from hh).const_mul
    (hiConstant m)).mono' (hf.norm.stronglyMeasurable.integral_prod_right'
    (ν:=volume)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hu
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hi_slice_bound m (ht.trans hu)

theorem hi_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    (∫ z, hi m z * Real.exp (-rad z /4) ∂hiMeasure T) ≤ C/T := by
  refine ⟨hiConstant m,hiConstant_pos m,?_⟩
  intro T hT
  have ht := zero_lt_one.trans_le hT
  have hh := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ht
  have hf := hi_integrable m hT
  unfold hiMeasure at hf ⊢
  rw [integral_prod _ hf]
  refine (integral_mono_ae hf.integral_prod_left
    ((show Integrable (fun t : ℝ => t^(-2:ℝ)) (volume.restrict (Ioi T)) from hh).const_mul
      (hiConstant m)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hu
    exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans
      (hi_slice_bound m (ht.trans hu)))
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ht,
    show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one]
  ring

end Critical.TwoLoop.Return.FinitePart
end

