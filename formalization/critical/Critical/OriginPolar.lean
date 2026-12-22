import Critical.OriginStep

/-! A second moment comparison for the cubic field and the
linearized contact reading, with no division by the mass. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open scoped ComplexConjugate
variable {x u h α : ℝ} {y z : ℂ}

def deviation (h u : ℝ) (y z : ℂ) : ℂ := z-y-((h*u:ℝ):ℂ)

theorem quadratic_identity (h x u : ℝ) (y z : ℂ) :
    h*(2*x*u)-(‖z‖^2-‖y‖^2) = 2*h*(x-y.re)*u -
      2*(conj y * deviation h u y z).re - ‖z-y‖^2 := by
  simp only [deviation,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem point_error (h x u : ℝ) (y z : ℂ) :
    |h*(2*x*u)-(‖z‖^2-‖y‖^2)| ≤
      2*|h| * (‖(x:ℂ)-y‖ * |u|) + 2*(‖y‖ * ‖deviation h u y z‖) +
        2*h^2*u^2 + 2*‖deviation h u y z‖^2 := by
  have he : |x-y.re| ≤ ‖(x:ℂ)-y‖ := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm ((x:ℂ)-y)
  have hx : |(conj y * deviation h u y z).re| ≤ ‖y‖ * ‖deviation h u y z‖ := by
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj])
  have hd : ‖z-y‖^2 ≤ 2*h^2*u^2 + 2*‖deviation h u y z‖^2 := by
    have hh := norm_add_le (deviation h u y z) ((h*u:ℝ):ℂ)
    rw [show deviation h u y z + ((h*u:ℝ):ℂ) = z-y from sub_add_cancel _ _,
      Complex.norm_real,Real.norm_eq_abs] at hh
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
    have hw := sq_nonneg (‖deviation h u y z‖-|h*u|)
    linarith only [hw,sq_abs (h*u)]
  rw [quadratic_identity,add_assoc (_+_) (2*h^2*u^2)]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [mul_assoc (2*|h|)]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
      (abs_nonneg _)) (by positivity)) (mul_le_mul_of_nonneg_left hx zero_le_two)
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hd

theorem sum_error (ht : 0 < t) (ha : 0 < α) (ha' : α ≤ 1) (hh : |h| ≤ α^3/16) :
    2*|h| * (t*α^4/16*(t*α)) + 2*(t*α*(|h| * (t*α^4/16))) +
      2*h^2*(t*α)^2 + 2*(|h| * (t*α^4/16))^2 ≤ |h| * (t^2*α^5/2) := by
  have he : t*α^4/16 ≤ t*α := (div_le_self (by positivity) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one ha.le ha' (by decide : (4:ℕ) ≠ 0)) ht.le)
  have hz : (|h| * (t*α^4/16))^2 ≤ h^2*(t*α)^2 := by
    rw [mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _)
  have hy := mul_le_mul_of_nonneg_right hh (show 0 ≤ |h| * (t*α)^2 by positivity)
  have hx := congrArg (fun x => x*(t*α)^2) (sq_abs h)
  dsimp only at hx
  linarith only [hy,hx,hz]

end Critical.Tangent.Origin
