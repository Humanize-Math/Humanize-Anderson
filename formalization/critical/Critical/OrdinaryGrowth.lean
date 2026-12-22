import Critical.MeanRate

/-! A continuous majorant with half-speed forward decay. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open Alarm.Mass.Force Set Filter MeasureTheory
set_option maxHeartbeats 320000

variable {N R D C Ψ H o s y t M ρ : ℝ}

def sourceHalf (N R D Ψ H ρ o y s : ℝ) :=
  D/N*(Real.exp ((o-s)/2)+ρ)+D/N*(Ψ*growth N R o s)+Real.exp (s-y)*H

def primitiveHalf (N R D Ψ H ρ o y s : ℝ) :=
  D/N*(-2*Real.exp ((o-s)/2)+ρ*(s-o))+D/R*(Ψ*growth N R o s)+Real.exp (s-y)*H

theorem sourceHalf_cont (N R D Ψ H ρ o y : ℝ) :
    Continuous (sourceHalf N R D Ψ H ρ o y) := by unfold sourceHalf growth; fun_prop

theorem primitiveHalf_deriv (hr : 0 < R) (hn : 0 < N) (D Ψ H ρ o y s : ℝ) :
    HasDerivAt (primitiveHalf N R D Ψ H ρ o y) (sourceHalf N R D Ψ H ρ o y s) s := by
  have ha := ((((hasDerivAt_id' s).const_sub o).div_const 2).exp).const_mul (-2)
  have hb := ((hasDerivAt_id' s).sub_const o).const_mul ρ
  have hc := ((((hasDerivAt_id' s).sub_const o).const_mul (R/N)).exp.const_mul Ψ).const_mul (D/R)
  have hd := (((hasDerivAt_id' s).sub_const y).exp).mul_const H
  convert ((((ha.add hb).const_mul (D/N)).add hc).add hd) using 1
  unfold sourceHalf growth
  simp only [mul_one,mul_neg,neg_neg]
  field_simp
  ring

theorem integral_sourceHalf (hn : 0 < N) (hr : 0 < R) (hd : 0 ≤ D) (hw : 0 ≤ Ψ)
    (hh : 0 ≤ H) (hp : 0 ≤ ρ) (hy : o ≤ y) (hl : y-o ≤ M*N) :
    (∫ s in Ioc o y, sourceHalf N R D Ψ H ρ o y s) ≤
      2*(D/N) + D*M*ρ + D/R*(Ψ*growth N R o y) + H := by
  rw [← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
      (f := primitiveHalf N R D Ψ H ρ o y)
      (by unfold primitiveHalf growth; fun_prop) (fun s _ => primitiveHalf_deriv hr hn D Ψ H ρ o y s)
      ((sourceHalf_cont ..).intervalIntegrable _ _)]
  have he : D/N*(ρ*(y-o)) ≤ D*M*ρ := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp)
      (show 0 ≤ D/N by positivity)).trans_eq ?_
    field_simp
    ring
  have h₁ : 0 ≤ D/N*Real.exp ((o-y)/2) := by positivity
  have h₂ : 0 ≤ D/R*Ψ := by positivity
  have h₃ : 0 ≤ Real.exp (o-y)*H := by positivity
  simp only [primitiveHalf, growth, sub_self,mul_zero,zero_div,Real.exp_zero]
  linarith only [he,h₁,h₂,h₃]

end Critical.Shield.Method.MeanPath
