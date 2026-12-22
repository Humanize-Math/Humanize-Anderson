import Critical.ClockTwistBase

/-! Completion of the square for the shifted heat contraction in a three-slot tree. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}

namespace Twist


theorem complete {q : ℝ} (hq : 0 ≤ q) (hs : ∀ i j, G i j = G j i) (t : ℝ)
    (l k : Grid 4) :
    gauss G t 1 l * gauss G t q (l+k) =
      gauss G t (q/(1+q)) k * shiftedHeat G t (1+q) ((q/(1+q)) • point k) l := by
  have he : point (l+k) = (1:ℝ) • point k + point l := by
    ext i
    simp [point,add_comm]
  rw [gauss_eq,gauss_eq,gauss_eq,shiftedHeat,← Real.exp_add,← Real.exp_add,he,
    add_comm (point l),polar hs,polar hs]
  congr 1
  field_simp
  ring

theorem conv_rule (r : Rule G t d) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (k : Grid 4) :
    Approx (wt G t) (fun l => gauss G t 1 l * gauss G t q (l+k))
      (κ/(1+q)^2 * gauss G t (q/(1+q)) k) (2000*d^2) := by
  have hp := hq.1
  have hc := r.step
  have hh := (pow_le_pow_left₀ hc.le r.small 2).trans (by norm_num : (1/128:ℝ)^2 ≤ 1/4096)
  have he := calibration ((q/(1+q)) • point k) r.positive r.wide r.symm r.time
    (by positivity : 0 < 1+q) (sq_pos_of_pos hc) hh
    (by rw [← pow_mul];exact (mul_le_mul_of_nonneg_left (by linarith only [hq.2]) r.time.le).trans r.window)
  have hk : κ/(1+q)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact κ_le.trans (one_le_pow₀ (le_add_of_nonneg_right hp))
  have hg (q) (h : 0 ≤ q) (k) : gauss G t q k ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (arg_nonneg r.wide r.time k))
  constructor
  · exact Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (fun l => mul_le_of_le_one_right (Real.exp_pos _).le (hg q hp (l+k))) r.ordinary.summable
  simp_rw [complete hp r.symm,tsum_mul_left]
  rw [mul_left_comm,mul_comm (κ/_),← mul_sub,abs_mul,abs_of_pos (show 0 < gauss G t (q/(1+q)) k from Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg _ (by positivity) k)).trans
    (he.trans (mul_le_of_le_one_right (by positivity) hk))

end Twist
end Critical.TwoLoop.Quadrature
