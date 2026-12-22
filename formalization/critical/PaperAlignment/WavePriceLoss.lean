import PaperAlignment.WavePriceTensor

/-! A bounded Lipschitz comparison constant independent of the target
parameter and of the two probability laws. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 205000


def lossPrice (j k : ℕ) :=
  max 1 (2*(2*Real.pi^2)*(scale k)^2*densityPrice j k +
         8*(2*Real.pi^2)*((scale k)^2)^2*varPrice j k)

private theorem truncate_diff (a b t : ℝ) :
    |min 1 |a-t| - min 1 (|b-t|)| ≤ min 1 |a-b| := by
  refine le_min ?_ ?_
  · have hh (x : ℝ) : 0 ≤ min 1 |x-t| := le_min zero_le_one (abs_nonneg _)
    apply abs_le.mpr
    constructor <;> linarith [hh a,hh b,min_le_left 1 |a-t|,min_le_left 1 |b-t|]
  · have h := abs_abs_sub_abs_le_abs_sub (a-t) (b-t)
    rw [sub_sub_sub_cancel_right] at h
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) h)

theorem loss_price (j k : ℕ) (t : ℝ) (x y : Fourier) :
    |loss j k t x - loss j k t y| ≤ lossPrice j k * dist x y := by
  have hn : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hn' := zero_lt_one.trans_le hn
  have hv : 1 ≤ (scale k)^2 * variance j k y := by
    have hh := (estimate_range (by positivity : 0 < (2:ℕ)^k)
      (fun p => offDiag j k (momentum p) y)).1
    push_cast at hh
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hn')).mp hh
  have hd : |density j k x| ≤ 2 := by
    have h := density_range j k x
    exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  have hr := read_bound (v := variance j k x) (q := density j k y) (one_le_pow₀ hn) (variance_pos j k y) hv
    ((by norm_num : (1:ℝ) ≤ 2).trans constant_lower) hd
    (empirical_lower j k x) (empirical_lower j k y)
  have h := truncate_diff (theta j k x) (theta j k y) t
  rw [theta,theta,sub_sub_sub_cancel_right] at h
  refine h.trans (hr.trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left (density_price j k x y) (by positivity))
    (mul_le_mul_of_nonneg_left (var_priced j k x y) (by positivity))).trans ?_
  rw [← mul_assoc (2*(2*Real.pi^2)*(scale k)^2),← mul_assoc (8*(2*Real.pi^2)*((scale k)^2)^2),← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

end Critical.Waves
