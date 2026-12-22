import Critical.ClockQuadratureApprox

/-! Continuum integrals for the two covariance profiles and the kinetic contraction. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set

theorem plain_cont : ContinuousOn (fun x : ℝ => κ/(1+x)^2) (Icc 0 1) := by
  refine continuousOn_const.div (by fun_prop) fun x hx => ?_
  have := hx.1
  positivity

theorem plain_integral : (∫ x in (0:ℝ)..1, κ/(1+x)^2) = κ/2 := by
  have hc := plain_cont
  rw [← Set.uIcc_of_le zero_le_one] at hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -κ/(1+x)) ?_
    hc.intervalIntegrable]
  · ring
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hp := hx.1
  convert (hasDerivAt_const x (-κ)).div ((hasDerivAt_id' x).const_add 1)
    (by positivity) using 1
  ring

theorem inserted_cont (M : ℝ) :
    ContinuousOn (fun x : ℝ => κ*M/(2*(1+x)^3)) (Icc 0 1) := by
  refine continuousOn_const.div (by fun_prop) fun x hx => ?_
  have := hx.1
  positivity

theorem inserted_integral (M : ℝ) :
    (∫ x in (0:ℝ)..1, κ*M/(2*(1+x)^3)) = 3*κ*M/16 := by
  have hc := inserted_cont M
  rw [← Set.uIcc_of_le zero_le_one] at hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (-κ*M/4)/(1+x)^2) ?_ hc.intervalIntegrable]
  · ring
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hp := hx.1
  convert (hasDerivAt_const x (-κ*M/4)).div (((hasDerivAt_id' x).const_add 1).pow 2)
    (by positivity) using 1
  field_simp
  ring

theorem damp_cont {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun q : ℝ => (1-q)*(κ*4/(2*(1+q*s)^3))) (Icc 0 1) := by
  refine (by fun_prop : ContinuousOn (fun q : ℝ => 1-q) (Icc 0 1)).mul
    (continuousOn_const.div (by fun_prop) fun q hq => ?_)
  have := hq.1
  positivity

theorem damp_integral {s : ℝ} (hs : 0 ≤ s) :
    (∫ q in (0:ℝ)..1, (1-q)*(κ*4/(2*(1+q*s)^3))) = κ/(1+s) := by
  have hc := damp_cont hs
  rw [← Set.uIcc_of_le zero_le_one] at hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun q => (2*q+(s-1)*q^2)*κ/(1+q*s)^2) ?_ hc.intervalIntegrable]
  · field_simp
    ring
  intro q hq
  rw [Set.uIcc_of_le zero_le_one] at hq
  have hp := hq.1
  have h := hasDerivAt_id' q
  convert (((h.const_mul 2).add ((h.pow 2).const_mul (s-1))).mul_const κ).div
    (((h.mul_const s).const_add 1).pow 2) (by positivity) using 1
  field_simp
  ring

theorem log_cont : ContinuousOn (fun s : ℝ => κ/(1+s)) (Icc 0 (1/2)) := by
  refine continuousOn_const.div (by fun_prop) fun s hs => ?_
  have := hs.1
  positivity

theorem log_integral :
    (∫ s in (0:ℝ)..(1/2), κ/(1+s)) = κ*Real.log (3/2) := by
  have hc := log_cont
  have he : (0:ℝ) ≤ 1/2 := by norm_num
  rw [← Set.uIcc_of_le he] at hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => κ*Real.log (1+s)) ?_ hc.intervalIntegrable]
  · norm_num
  intro s hs
  rw [Set.uIcc_of_le he] at hs
  have hp := hs.1
  convert (((hasDerivAt_id' s).const_add 1).log (by positivity)).const_mul κ using 1
  ring

end Critical.TwoLoop.Quadrature

