import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Critical.Shape.Ellipse
open Set MeasureTheory
set_option maxHeartbeats 600000

theorem ellipse_order {a : ℝ} (ha : 1 < a) :
    0 < (a⁻¹)^2 ∧ (a⁻¹)^2 < a^2 ∧ a^2*(a⁻¹)^2 = 1 := by
  have hp := zero_lt_one.trans ha
  have hx := (inv_lt_one_of_one_lt₀ ha).trans ha
  refine ⟨by positivity,by gcongr,?_⟩
  rw [← mul_pow,mul_inv_cancel₀ hp.ne',one_pow]

private theorem den_pos {A B t : ℝ} (hb : 0 < B) (h : B < A)
    (ht : t ∈ Icc (0:ℝ) 1) : 0 < A*t+B*(1-t) := by
  linarith only [hb,mul_nonneg (sub_nonneg.mpr h.le) ht.1]

theorem log_average {A B : ℝ} (hb : 0 < B) (h : B < A) (he : A*B = 1) :
    (1/2:ℝ)*(∫ t in (0:ℝ)..1, Real.log (A*t+B*(1-t))) =
      (1/2:ℝ)*((A*Real.log A - B*Real.log B)/(A-B) - 1) ∧
    0 < (1/2:ℝ)*(∫ t in (0:ℝ)..1, Real.log (A*t+B*(1-t))) := by
  have hd := sub_pos.mpr h
  constructor
  · have hh := intervalIntegral.mul_integral_comp_mul_add (a:=(0:ℝ)) (b:=1) (f:=Real.log) (c:=A-B) (d:=B)
    rw [mul_zero,zero_add,mul_one,sub_add_cancel,integral_log] at hh
    simp_rw [show ∀ t : ℝ, A*t+B*(1-t) = (A-B)*t+B from fun _ => by ring]
    congr 1
    rw [eq_sub_iff_add_eq,eq_div_iff hd.ne']
    linarith only [hh]
  let w := fun t => A*t+B*(1-t)
  have hc : Continuous w := by unfold w;fun_prop
  have hp {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 < w t := den_pos hb h ht
  have hr {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 < w (1-t) :=
    hp ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hu : ContinuousOn (fun t => Real.log (w t)) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hc.continuousOn.log (fun _ ht => (hp ht).ne')
  have hv : ContinuousOn (fun t => Real.log (w (1-t))) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (hc.comp (continuous_const.sub continuous_id)).continuousOn.log (fun _ ht => (hr ht).ne')
  have hp' : 0 < ∫ t in (0:ℝ)..1, Real.log (w t) + Real.log (w (1-t)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hu.add hv).intervalIntegrable) ?_ zero_lt_one
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    rw [← Real.log_mul (hp ht').ne' (hr ht').ne']
    apply Real.log_pos
    have hid : w t * w (1-t) = A*B+(A-B)^2*t*(1-t) := by unfold w;ring
    rw [hid,he]
    exact lt_add_of_pos_right _ (mul_pos (mul_pos (sq_pos_of_pos hd) ht.1) (sub_pos.mpr ht.2))
  have hs := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) (fun t => Real.log (w t)) 1
  rw [sub_self,sub_zero] at hs
  rw [intervalIntegral.integral_add hu.intervalIntegrable hv.intervalIntegrable,hs] at hp'
  exact mul_pos (by norm_num) (by linarith only [hp'])

theorem angle_excess {A B : ℝ} (hb : 0 < B) (h : B < A) :
    0 < (∫ t in (0:ℝ)..1, A*t/(A*t+B*(1-t))) - 1/2 := by
  have hc : ContinuousOn (fun t => A*t/(A*t+B*(1-t))) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ ht => (den_pos hb h ht).ne')
  have hi : ContinuousOn (fun t : ℝ => t) (uIcc (0:ℝ) 1) := continuous_id.continuousOn
  have hl : 0 < ∫ t in (0:ℝ)..1, A*t/(A*t+B*(1-t)) - t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hc.sub hi).intervalIntegrable) ?_ zero_lt_one
    intro t ht
    rw [sub_pos,lt_div_iff₀ (den_pos hb h (Ioo_subset_Icc_self ht))]
    linarith only [mul_pos (mul_pos (sub_pos.mpr h) ht.1) (sub_pos.mpr ht.2)]
  rw [intervalIntegral.integral_sub hc.intervalIntegrable hi.intervalIntegrable,integral_id] at hl
  norm_num at hl
  exact sub_pos.mpr hl

end Critical.Shape.Ellipse
end
