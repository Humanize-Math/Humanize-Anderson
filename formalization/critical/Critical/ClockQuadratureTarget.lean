import Critical.ClockQuadratureProfile
import Critical.ClockProfileCancel

/-! Quadrature of the full covariance correction at zero external momentum. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes Physical.Backward
set_option maxHeartbeats 450000

variable {G D : KineticMatrix} {t d b A : ℝ} {Y : Grid 4 → ℝ}

namespace Rule
variable (r : Rule G t d)
include r

theorem profile_sum (hD : ∀ i j, |D i j| ≤ 2) (hr : ∀ i j, D i j = D j i)
    (hb : |b| ≤ 1) :
    Approx (wt G t) (fun k => gauss G t 1 k * profile G D t b k)
      (target κ b ((G⁻¹*D).trace/4)/2) (60000*d) := by
  have he := (r.ordinary.add
    ((((r.ordinary.sub r.integrated).scale 2).sub (r.log_term.scale 3)).scale
      (b*κ))).sub ((r.tilted_integral hD hr).scale 2)
  have hc : |b*κ| ≤ 1 := by
    rw [abs_mul,abs_of_pos κ_pos]
    exact (mul_le_of_le_one_left κ_pos.le hb).trans κ_le
  simp_rw [profile_eq]
  rw [show target κ b ((G⁻¹*D).trace/4)/2 =
      κ+b*κ*(2*(κ-κ/2)-3*(κ*Real.log (3/2)))-2*(3*κ*(G⁻¹*D).trace/16) by
        unfold target corr coeff
        ring]
  apply he.mono
  have hp := r.step
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hc hp.le,hp]

theorem half_sum : wt G t * (∑' k, gauss G t (1/2) k) ≤ 5 ∧
    Summable (gauss G t (1/2)) := by
  have hd := r.step
  have hu := r.small
  have he := calibration r.positive r.wide r.symm r.time (show (0:ℝ) < 1/2 by norm_num)
    (sq_pos_of_pos hd) ((pow_le_pow_left₀ hd.le hu 2).trans (by norm_num))
    (by rw [← pow_mul]; linarith only [r.window,r.time])
  have hs : d^2 ≤ (1/128:ℝ)^2 := pow_le_pow_left₀ hd.le hu 2
  have hi := mul_le_mul hs κ_le κ_pos.le (sq_nonneg _)
  rw [total,show κ/(1/2)^2 = 4*κ by ring] at he
  exact ⟨by linarith only [(abs_le.mp he).2,hi,κ_le],
    gaussian_sum r.positive r.wide r.symm r.time (by norm_num)⟩

theorem loss (hA : 0 ≤ A) (hy : ∀ k, |Y k| ≤ A*Real.exp (arg G t k/2)) :
    Approx (wt G t) (fun k => gauss G t 1 k * Y k) 0 (5*A) := by
  obtain ⟨hh,hs⟩ := r.half_sum
  have he (k : Grid 4) : ‖gauss G t 1 k * Y k‖ ≤ A*gauss G t (1/2) k := by
    have hg : 0 < gauss G t 1 k := Real.exp_pos _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hg]
    refine (mul_le_mul_of_nonneg_left (hy k) hg.le).trans_eq ?_
    unfold gauss
    rw [mul_left_comm,← Real.exp_add,show -1*arg G t k + arg G t k/2 =
      -(1/2)*arg G t k by ring]
  have hw : 0 < wt G t := by unfold wt; have := r.time; have := r.positive; positivity
  have hz := Summable.of_norm_bounded _ (hs.mul_left A) he
  refine ⟨hz,?_⟩
  have hc := norm_tsum_le_tsum_norm hz.norm
  have h₀ := hc.trans (hz.norm.tsum_le_tsum he (hs.mul_left A))
  rw [Real.norm_eq_abs,tsum_mul_left] at h₀
  rw [sub_zero,abs_mul,abs_of_pos hw]
  linarith only [mul_le_mul_of_nonneg_left h₀ hw.le,mul_le_mul_of_nonneg_right hh hA]

theorem observed (hD : ∀ i j, |D i j| ≤ 2) (hr : ∀ i j, D i j = D j i)
    (hb : |b| ≤ 1) (hA : 0 ≤ A)
    (hy : ∀ k, |Y k-profile G D t b k| ≤ A*Real.exp (arg G t k/2)) :
    Approx (wt G t) (fun k => gauss G t 1 k * Y k)
      (target κ b ((G⁻¹*D).trace/4)/2) (60000*d+5*A) := by
  have he := (r.profile_sum hD hr hb).add (r.loss (Y := fun k => Y k-profile G D t b k)
    hA hy)
  simp only [add_zero,← mul_add,add_sub_cancel] at he
  exact he

end Rule

end Critical.TwoLoop.Quadrature

