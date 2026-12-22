import Critical.AlarmScaleExponent

/-! A continuous majorant for the integral inequality. The initial
transient decays forwards. The quadratic source decays backwards
from the observation time. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open Alarm.Mass.Force Set Filter MeasureTheory
set_option maxHeartbeats 320000

variable {N R D C Ψ H o s y t M ρ : ℝ}


def growth (N R o s : ℝ) := Real.exp (R/N*(s-o))

theorem growth_pos (N R o s : ℝ) : 0 < growth N R o s := Real.exp_pos _

theorem growth_mono (hn : 0 < N) (hr : 0 < R) (h : s ≤ t) :
    growth N R o s ≤ growth N R o t :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (by positivity))

theorem growth_one (hn : 0 < N) (hr : 0 < R) (h : o ≤ s) :
    1 ≤ growth N R o s := by
  simpa only [growth,sub_self,mul_zero,Real.exp_zero] using growth_mono (o := o) hn hr h

theorem growth_bound (hn : 0 < N) (hr : 0 < R) (h : t-o ≤ M*N) :
    growth N R o t ≤ Real.exp (R*M) := by
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ R/N by positivity)).trans_eq ?_
  field_simp
  ring

def source (N R D Ψ H ρ o y s : ℝ) :=
  D/N*(Real.exp (o-s)+ρ)+D/N*(Ψ*growth N R o s)+Real.exp (s-y)*H

def primitive (N R D Ψ H ρ o y s : ℝ) :=
  D/N*(-Real.exp (o-s)+ρ*(s-o))+D/R*(Ψ*growth N R o s)+Real.exp (s-y)*H

theorem source_cont (N R D Ψ H ρ o y : ℝ) :
    Continuous (source N R D Ψ H ρ o y) := by unfold source growth; fun_prop

theorem primitive_deriv (hr : 0 < R) (hn : 0 < N) (D Ψ H ρ o y s : ℝ) :
    HasDerivAt (primitive N R D Ψ H ρ o y) (source N R D Ψ H ρ o y s) s := by
  have ha := ((hasDerivAt_id' s).const_sub o).exp.neg
  have hb := ((hasDerivAt_id' s).sub_const o).const_mul ρ
  have hc := ((((hasDerivAt_id' s).sub_const o).const_mul (R/N)).exp.const_mul Ψ).const_mul (D/R)
  have hd := (((hasDerivAt_id' s).sub_const y).exp).mul_const H
  convert ((((ha.add hb).const_mul (D/N)).add hc).add hd) using 1
  unfold source growth
  simp only [mul_one,mul_neg,neg_neg]
  field_simp
  ring

theorem integral_source (hn : 0 < N) (hr : 0 < R) (hd : 0 ≤ D) (hw : 0 ≤ Ψ)
    (hh : 0 ≤ H) (hp : 0 ≤ ρ) (hy : o ≤ y) (hl : y-o ≤ M*N) :
    (∫ s in Ioc o y, source N R D Ψ H ρ o y s) ≤
      D/N + D*M*ρ + D/R*(Ψ*growth N R o y) + H := by
  rw [← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
      (f := primitive N R D Ψ H ρ o y)
      (by unfold primitive growth; fun_prop) (fun s _ => primitive_deriv hr hn D Ψ H ρ o y s)
      ((source_cont ..).intervalIntegrable _ _)]
  have he : D/N*(ρ*(y-o)) ≤ D*M*ρ := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp)
      (show 0 ≤ D/N by positivity)).trans_eq ?_
    field_simp
    ring
  have h₁ : 0 ≤ D/N*Real.exp (o-y) := by positivity
  have h₂ : 0 ≤ D/R*Ψ := by positivity
  have h₃ : 0 ≤ Real.exp (o-y)*H := by positivity
  simp only [primitive, growth, sub_self,mul_zero,Real.exp_zero]
  linarith only [he,h₁,h₂,h₃]

end Critical.Shield.Method.MeanPath
