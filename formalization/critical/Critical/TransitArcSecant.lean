import Critical.TransitArcPairedModes

noncomputable section
namespace Critical.LinearFlow.Meter
open Shield.Alarm.Mass Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D
open TwoLoop.Return.Difference
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N D E m : ℝ} {V W : Grid 4 → Ω → ℝ} {X Y : Ω → ℝ}


theorem variance_velocity {u : ℝ} (hu : 0 < u) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hc : |∫ z, (X z - ∫ r, X r ∂μ) * ((Y z - X z)/u) ∂μ| ≤ E)
    (hs : (∫ z, (Y z - X z)^2 ∂μ) ≤ E*u) :
    |variance Y μ - variance X μ| ≤ 3*E*u := by
  have hd := hy.sub hx
  have he (z) : Y z = X z+(Y-X) z := (add_sub_cancel _ _).symm
  have hm : cov μ X (Y-X) =
      (∫ z, (X z - ∫ r, X r ∂μ)*((Y z - X z)/u) ∂μ) * u := by
    rw [← integral_mul_const]
    simp_rw [mul_assoc,div_mul_cancel₀ _ hu.ne',sub_mul]
    have hi : Integrable (fun z => X z*(Y z-X z)) μ := hx.integrable_mul hd
    have hj : Integrable (fun z => Y z-X z) μ := hd.integrable one_le_two
    rw [integral_sub hi (hj.const_mul _),integral_const_mul]
    rfl
  rw [← cov_self hy,← cov_self hx,gain_eq hx hd he,add_sub_cancel_left,gain,
    cov_self hd,hm]
  refine (abs_add_le ..).trans ((add_le_add ?_ ?_).trans_eq
    (by ring : 2*(E*u)+E*u = 3*E*u))
  · rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hu.le) (by norm_num)
  rw [abs_of_nonneg (variance_nonneg _ _)]
  exact (variance_le_expectation_sq hd.aestronglyMeasurable).trans hs

theorem mean_velocity {u : ℝ} (hu : 0 < u) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hc : |(∫ z, (Y z - X z)/u ∂μ) - m| ≤ E) :
    |(∫ z, Y z ∂μ) - (∫ z, X z ∂μ) - m*u| ≤ E*u := by
  have hh := mul_le_mul_of_nonneg_right hc hu.le
  rw [← integral_sub (hy.integrable one_le_two) (hx.integrable one_le_two),
    ← div_mul_cancel₀ (∫ z, Y z - X z ∂μ) hu.ne',← integral_div,← sub_mul,
    abs_mul,abs_of_pos hu]
  exact hh

end Critical.LinearFlow.Meter
