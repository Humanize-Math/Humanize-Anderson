import Critical.LoopSigned
import Critical.LoopTorus

/-! The Euclidean signed heat weight is the time derivative of
twice the normalized one-time average. This evaluates the universal
coefficient without differentiating an asymptotic remainder. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

variable {a b : UnitTorusMollifier} {K t T : ℝ}

def weightPrimitive (m : UnitTorusMollifier) (t : ℝ) := 2*t*weight m t

theorem primitive_derivative (he : ∀ x, velocity m x = K * (a.φ x - b.φ x))
    (ht : 0 < t) :
    HasDerivAt (weightPrimitive m) (K * (weight a t - weight b t)) t := by
  let F (x : X) := Real.exp (-squareSum x / (4*t))/t
  have hc : Continuous F := by unfold F squareSum;fun_prop
  have hd := variation m hc
  simp only [smul_eq_mul] at hd
  have hi : (∫ x, velocity m x * F x) = K*(weight a t - weight b t) := by
    simp_rw [he,mul_assoc K,sub_mul,integral_const_mul]
    unfold F weight
    rw [integral_sub (integrable_weight a ht) (integrable_weight b ht)]
  rw [hi] at hd
  let u (r : ℝ) := (Real.log r-Real.log t)/2
  have hu : HasDerivAt u (t⁻¹/2) t := ((Real.hasDerivAt_log ht.ne').sub_const _).div_const _
  have hz : u t = 0 := by simp [u]
  have hv := ((hd.comp_of_eq t hu hz.symm).const_mul (2*t))
  rw [show 2*t*(K*(weight a t-weight b t)*(t⁻¹/2)) = K*(weight a t-weight b t) by
    field_simp;ring] at hv
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  have hr' : Real.exp (-u r) ^ 2 = t / r := by
    rw [sq,← Real.exp_add,show -u r+-u r = Real.log t - Real.log r by unfold u;ring,
      Real.exp_sub,Real.exp_log ht,Real.exp_log hr]
  simp only [weightPrimitive,weight,Function.comp_apply,F,squareSum_smul,hr']
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show -(t/r * squareSum x) / (4*t) = -squareSum x / (4*r) by field_simp;ring]
  field_simp
  ring

theorem primitive_zero :
    Tendsto (weightPrimitive m) (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun t : ℝ => 2*t*(m.bound*(4*Real.pi)^2*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => 2*t*(m.bound*(4*Real.pi)^2*t)) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hx)) (weight_nonneg m hx)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_le_mul_of_nonneg_left (weight_upper m hx) (mul_nonneg (by norm_num) (le_of_lt hx))

theorem primitive_close (ht : 0 < T) :
    |weightPrimitive m T - 2| ≤ 2*m.radius^2/T := by
  rw [weightPrimitive,show 2*T*weight m T-2 = 2*T*(weight m T-T⁻¹) by field_simp;ring,
    abs_mul,abs_of_pos (show 0 < 2*T by positivity)]
  exact (mul_le_mul_of_nonneg_left (fall_weight m ht) (by positivity : 0 ≤ 2*T)).trans_eq
    (by field_simp;ring)

end Critical.TwoLoop.Return
