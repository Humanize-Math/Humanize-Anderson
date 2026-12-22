import Critical.FastMix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NoncommRing

/-! Appendix C.3. The algebra of the two test columns, the subtraction of the
deterministic resolvent, and the sharp scalar estimate in the heat time. -/
noncomputable section
namespace Critical.LinearFlow.Meter
set_option maxHeartbeats 420000

section
variable {A : Type*} [Ring A]

/-- In the tested differential the symbols are
u = K V, v = V K, d = δD and c = δL. -/
theorem tested_reference (u v d c : A) :
    (d+c)*(1+u)+(1+v)*(d+c)-(d+c)-(1+v)*c*(1+u) =
      d+d*u+v*d-v*c*u := by
  noncomm_ring

/-- Only products of bounded operators occur in this identity. -/
theorem split_reference {R R₀ K₀ R' X : A}
    (hr : (1+R*X)*R₀ = R) (hk : K₀*(1+X*R') = R') :
    R-R' = (1+R*X)*(R₀-K₀)*(1+X*R') := by
  rw [mul_sub,sub_mul,hr,mul_assoc (1+R*X) K₀,hk]
  noncomm_ring

theorem split_centered_reference {R R₀ K₀ R' X V₀ : A}
    (hr : (1+R*X)*R₀ = R) (hk : K₀*(1+X*R') = R')
    (h₀ : R₀-K₀ = K₀*V₀*K₀) (K : A) :
    (R-K)-(R'-K) = (1+R*X)*K₀*V₀*K₀*(1+X*R') := by
  rw [sub_sub_sub_cancel_right,split_reference hr hk,h₀]
  simp only [mul_assoc]

end

theorem budget_equality {C D K N δ ξ : ℝ} (hn : 0 < N)
    (he : 2*ξ+δ = 1/2) (hk : 4*price C D ≤ K) : Budget C D K N δ ξ := by
  unfold Budget
  calc
    _ = 2*price C D*N^(2*ξ+-(1/2:ℝ)) := by rw [Real.rpow_add hn]; ring
    _ = 2*price C D*N^(-δ) := by rw [show 2*ξ+-(1/2:ℝ) = -δ by linarith]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hk]) (by positivity)

theorem heat_time_derivative {t l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    HasDerivAt (fun s : ℝ => l/(Real.exp (s*l)-1))
      (-(l^2/(4*Real.sinh (t*l/2)^2))) t ∧
      l^2/(4*Real.sinh (t*l/2)^2) ≤ 1/t^2 := by
  have hp := mul_pos ht hl
  have hm := half_pos hp
  have h₀ := Real.self_le_sinh_iff.mpr hm.le
  have hs := hm.trans_le h₀
  have hn := sub_pos.mpr (Real.one_lt_exp_iff.mpr hp)
  constructor
  · have hh := (hasDerivAt_const t l).div
      ((((hasDerivAt_id' t).mul_const l).exp).sub_const 1) hn.ne'
    apply hh.congr_deriv
    have hid : 4*Real.sinh (t*l/2)^2*Real.exp (t*l) = (Real.exp (t*l)-1)^2 := by
      have he : Real.exp (t*l) = Real.exp (t*l/2)^2 := by
        rw [sq,← Real.exp_add,add_halves]
      rw [he, Real.sinh_eq, Real.exp_neg]
      have he' := Real.exp_pos (t*l/2)
      field_simp
      ring
    field_simp
    nlinarith only [hid]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ hm.le h₀ 2]

end Critical.LinearFlow.Meter
