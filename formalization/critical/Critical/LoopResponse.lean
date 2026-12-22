import Critical.LoopTriangle

/-! Evaluation of the heat triangle on a single Fourier mode.
The zero spatial mode is included since the reference mass is positive. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}

def response (a T : ℝ) := (1-Real.exp (-a*T))/a

def primitive (a B t : ℝ) := -((a*(t-B)+1)/a^2) * Real.exp (-a*t)

private theorem primitive_deriv {a : ℝ} (ha : 0 < a) (B t : ℝ) :
    HasDerivAt (primitive a B) ((t-B) * Real.exp (-a*t)) t := by
  have hh := ((((hasDerivAt_id' t).sub_const B).const_mul a).add_const 1).div_const (a^2)
  have he := ((hasDerivAt_id' t).const_mul (-a)).exp
  convert hh.neg.mul he using 1
  field_simp
  ring

theorem interval {a : ℝ} (ha : 0 < a) (B l u : ℝ) :
    (∫ t in l..u, (t-B) * Real.exp (-a*t)) = primitive a B u - primitive a B l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv ha B t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem heat_triangle {a : ℝ} (ha : 0 < a) (ht : 0 < T) :
    triangle (fun t => t * Real.exp (-a*t)) T = response a T ^ 2 := by
  have h₁ := interval ha 0 0 T
  simp only [sub_zero] at h₁
  have h₂ : (∫ t in T..2*T, t*Real.exp (-a*t)*tilt T t) =
      -(∫ t in T..2*T, (t-2*T)*Real.exp (-a*t)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith only [ht])]
    intro t h
    have hh := ht.trans_le h.1
    unfold tilt
    field_simp
    ring
  rw [triangle,h₁,h₂,interval ha]
  unfold primitive response
  rw [mul_zero,Real.exp_zero,show -a*(2*T) = -a*T + -a*T by ring,Real.exp_add]
  field_simp
  ring

theorem triangle_scale (f : ℝ → ℝ) (B T : ℝ) :
    triangle (fun t => B * f t) T = B * triangle f T := by
  unfold triangle
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul,mul_add]

end Critical.TwoLoop.Return
