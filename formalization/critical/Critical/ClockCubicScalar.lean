import Critical.ClockQuadratureTarget

/-! Reductions of the scaled radial integrals appearing in the cubic contraction. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 450000

variable {a q : ℝ}

theorem scalar_exp (ha : 1 ≤ a) :
    (∫ v in (0:ℝ)..1, κ/(1+(a-1)*v)^2) = κ/a := by
  simp_rw [show ∀ x : ℝ, κ/x^2 = κ*(1/x^2) from fun x => by ring]
  rw [intervalIntegral.integral_const_mul,
    affine_inverse_square zero_lt_one (sub_nonneg.mpr ha)]
  rw [add_sub_cancel,one_mul]
  ring

theorem scalar_insert (ha : 1 ≤ a) (M : ℝ) :
    (∫ v in (0:ℝ)..1, v*(κ*M/(2*(1+(a-1)*v)^3))) = κ*(M/4)/a^2 := by
  have hh := sub_nonneg.mpr ha
  have hp := zero_lt_one.trans_le ha
  have hc : ContinuousOn (fun v => v*(κ*M/(2*(1+(a-1)*v)^3))) (Icc 0 1) := by
    refine (continuousOn_id' _).mul (continuousOn_const.div (by fun_prop) fun v hv => ?_)
    have := hv.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => (κ*M/4)*v^2/(1+(a-1)*v)^2) ?_
    (hc.intervalIntegrable_of_Icc zero_le_one)]
  · norm_num
    field_simp
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  have hn := hv.1
  have h := hasDerivAt_id' v
  convert ((h.pow 2).const_mul (κ*M/4)).div
    (((h.const_mul (a-1)).const_add 1).pow 2) (by positivity) using 1
  field_simp
  ring

theorem scalar_k (ha : 1 ≤ a) :
    (∫ q in (0:ℝ)..1, κ/(a+q)) = κ*Real.log (1+1/a) := by
  have hp := zero_lt_one.trans_le ha
  have hc : ContinuousOn (fun q => κ/(a+q)) (Icc 0 1) := by
    refine continuousOn_const.div (by fun_prop) fun q hq => ?_
    have := hq.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q => κ*Real.log (a+q))
    ?_ (hc.intervalIntegrable_of_Icc zero_le_one)]
  · rw [show 1+1/a = (a+1)/a by field_simp,Real.log_div (by positivity) hp.ne',add_zero]
    ring
  intro q hq
  rw [uIcc_of_le zero_le_one] at hq
  have hn := hq.1
  convert (((hasDerivAt_id' q).const_add a).log (by positivity)).const_mul κ using 1
  ring

theorem scalar_xk (ha : 1 ≤ a) (M : ℝ) :
    (∫ q in (0:ℝ)..1, M/(a+q)^2) = M*(1/a-1/(a+1)) := by
  have hp := zero_lt_one.trans_le ha
  simp_rw [show ∀ q : ℝ, M/(a+q)^2 = M*(1/(a+1*q)^2) from fun q => by ring]
  rw [intervalIntegral.integral_const_mul,affine_inverse_square hp zero_le_one]
  field_simp

theorem scalar_j_aux (ha : 1 ≤ a) (hq : 0 ≤ q) :
    (∫ s in (0:ℝ)..(1/2), (q-1)*(κ/(a+s*q)^2)) = (q-1)*κ/(a*(2*a+q)) := by
  have hp := zero_lt_one.trans_le ha
  have he : (0:ℝ) ≤ 1/2 := by norm_num
  have hc : ContinuousOn (fun s => (q-1)*(κ/(a+s*q)^2)) (Icc 0 (1/2)) := by
    refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun s hs => ?_)
    have := hs.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => (q-1)*κ*s/(a*(a+s*q))) ?_ (hc.intervalIntegrable_of_Icc he)]
  · norm_num
    field_simp
    ring_nf
    simp
  intro s hs
  rw [uIcc_of_le he] at hs
  have hn := hs.1
  have h := hasDerivAt_id' s
  convert (h.const_mul ((q-1)*κ)).div
    (((h.mul_const q).const_add a).const_mul a) (by positivity) using 1
  field_simp
  ring

theorem scalar_j (ha : 1 ≤ a) :
    (∫ q in (0:ℝ)..1, (q-1)*κ/(a*(2*a+q))) =
      κ*(1/a-(2+1/a)*Real.log (1+1/(2*a))) := by
  have hp := zero_lt_one.trans_le ha
  have hc : ContinuousOn (fun q => (q-1)*κ/(a*(2*a+q))) (Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_
    have := hq.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun q => κ*(q/a - (2+1/a)*Real.log (2*a+q))) ?_
    (hc.intervalIntegrable_of_Icc zero_le_one)]
  · rw [show 1+1/(2*a) = (2*a+1)/(2*a) by field_simp,Real.log_div (by positivity)
      (by positivity),add_zero]
    ring
  intro q hq
  rw [uIcc_of_le zero_le_one] at hq
  have hn := hq.1
  have h := hasDerivAt_id' q
  convert ((h.div_const a).sub
    (((h.const_add (2*a)).log (by positivity)).const_mul (2+1/a))).const_mul κ using 1
  field_simp
  ring

end Critical.TwoLoop.Quadrature

