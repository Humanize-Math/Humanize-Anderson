import Critical.LoopWeight
import Critical.LoopFinite

/-! The exact normalized time density of a compactly supported
mollifier has a finite logarithmic part with explicit error constant. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 410000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ}

theorem square_bound (x : X) (hx : ‖x‖ ≤ m.radius) : squareSum x ≤ 4*m.radius^2 := by
  calc
    _ ≤ ∑ _ : Fin 4, m.radius^2 := by
      exact Finset.sum_le_sum (fun j _ => sq_le_sq.mpr
        (((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x j).trans hx)).trans
          (le_abs_self _)))
    _ = _ := by simp

theorem fall_point (ht : 0 < t) (x : X) :
    |m.φ x * (Real.exp (-squareSum x / (4*t))/t) - m.φ x * t⁻¹| ≤
      m.φ x * (m.radius^2 * (1/t^2)) := by
  by_cases hx : m.radius < ‖x‖
  · simp [m.support x hx]
  have hh := square_bound m x (not_lt.mp hx)
  rw [← mul_sub,abs_mul,abs_of_nonneg (m.nonneg x)]
  apply mul_le_mul_of_nonneg_left _ (m.nonneg x)
  rw [abs_sub_comm,← one_div,← sub_div,abs_div,abs_of_pos ht,
    abs_of_nonneg (sub_nonneg.mpr (exp_bound ht x))]
  have hl := Real.add_one_le_exp (-squareSum x / (4*t))
  calc
    _ ≤ (squareSum x/(4*t))/t := div_le_div_of_nonneg_right
      (by rw [neg_div] at hl ⊢;linarith only [hl]) ht.le
    _ ≤ (4*m.radius^2/(4*t))/t := by gcongr
    _ = _ := by field_simp;ring

theorem fall_weight (ht : 0 < t) :
    |weight m t - t⁻¹| ≤ m.radius^2 * (1/t^2) := by
  have he (c : ℝ) : (∫ x, m.φ x * c) = c := by rw [integral_mul_const,m.mass,one_mul]
  have hi := integrable_weight m ht
  have hj := (density_int m).mul_const t⁻¹
  unfold weight
  rw [← he t⁻¹,← integral_sub hi hj]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hi.sub hj).abs
    ((density_int m).mul_const _) (fall_point m ht)).trans_eq (he _))

theorem weight_int (ht : 0 < T) : IntervalIntegrable (weight m) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  have hj := density_bound m
  have hi : IntegrableOn (fun _ => m.bound * (4*Real.pi)^2*T) (Ioc (0:ℝ) T) :=
    integrableOn_const.mpr (.inr (by simp))
  refine Integrable.mono' hi (weight_measurable m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hx
  rw [Real.norm_eq_abs,abs_of_nonneg (weight_nonneg m hx.1)]
  exact (weight_upper m hx.1).trans (mul_le_mul_of_nonneg_left hx.2 (by positivity))

theorem physical_profile : Profile (weight m) (m.radius^2) :=
  ⟨sq_nonneg _,fun _ => weight_int m,fun _ ht => fall_weight m (zero_lt_one.trans_le ht)⟩

end Critical.TwoLoop.Return
