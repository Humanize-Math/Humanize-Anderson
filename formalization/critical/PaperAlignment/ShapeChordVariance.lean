import Critical.TransitArcSecant

/-! The exact exceptional-set term in the differentiated variance.
The sign of the physical increment is arbitrary. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
open MeasureTheory ProbabilityTheory Filter Set Topology
open Critical.LinearFlow.Meter Critical.Shield.Alarm.Mass
set_option maxHeartbeats 260000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y C : Ω → ℝ} {E : Set Ω} {u : ℝ}

theorem variance_defect (hu : u ≠ 0) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hi : MemLp C 2 μ) (hc : ∀ᵐ z ∂μ, |(Y z-X z)/u| ≤ C z) :
    |(variance Y μ - variance X μ)/u -
       2 * (∫ z, (X z - ∫ r, X r ∂μ) * ((Y z - X z)/u) ∂μ)| ≤
      |u| * ∫ z, C z ^ 2 ∂μ := by
  have hd := hy.sub hx
  have he (z) : Y z = X z+(Y-X) z := (add_sub_cancel _ _).symm
  have hm : cov μ X (Y-X) =
      (∫ z, (X z - ∫ r, X r ∂μ)*((Y z - X z)/u) ∂μ) * u := by
    rw [← integral_mul_const]
    simp_rw [mul_assoc,div_mul_cancel₀ _ hu,sub_mul]
    have hi : Integrable (fun z => X z*(Y z-X z)) μ := hx.integrable_mul hd
    have hj : Integrable (fun z => Y z-X z) μ := hd.integrable one_le_two
    rw [integral_sub hi (hj.const_mul _),integral_const_mul]
    rfl
  rw [← cov_self hy,← cov_self hx,gain_eq hx hd he,add_sub_cancel_left,Critical.LinearFlow.Meter.gain,
    cov_self hd,hm,add_div,← mul_assoc,mul_div_cancel_right₀ _ hu,add_sub_cancel_left,
    abs_div,abs_of_nonneg (variance_nonneg _ _),div_le_iff₀ (abs_pos.mpr hu)]
  refine (variance_le_expectation_sq hd.aestronglyMeasurable).trans ?_
  rw [mul_right_comm,← sq,sq_abs,←integral_const_mul]
  refine integral_mono_ae hd.integrable_sq (hi.integrable_sq.const_mul _) ?_
  filter_upwards [hc] with z hz
  have ht := (div_le_iff₀ (abs_pos.mpr hu)).mp (show |Y z-X z|/|u| ≤ C z by rwa [← abs_div])
  change (Y z-X z)^2 ≤ _
  rw [← sq_abs (Y z-X z),mul_comm (u^2),← sq_abs u,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ht _

theorem variance_restricted {Y : ℕ → Ω → ℝ} {θ : ℕ → ℝ} {L : ℝ}
    (hE : MeasurableSet E) (hn : ∀ n, θ n ≠ 0) (ht : Tendsto θ atTop (𝓝 0))
    (hx : MemLp X 2 μ) (hy : ∀ n, MemLp (Y n) 2 μ) (hi : MemLp C 2 μ)
    (hc : ∀ n, ∀ᵐ z ∂μ, |(Y n z-X z)/θ n| ≤ C z)
    (hl : Tendsto (fun n => ∫ z in E, (X z - ∫ r, X r ∂μ)*((Y n z-X z)/θ n) ∂μ)
      atTop (𝓝 L)) :
    Tendsto (fun n => (variance (Y n) μ - variance X μ)/θ n -
      2 * (∫ z in Eᶜ, (X z - ∫ r, X r ∂μ)*((Y n z-X z)/θ n) ∂μ))
      atTop (𝓝 (2*L)) := by
  let f := fun n z => (X z - ∫ r, X r ∂μ)*((Y n z-X z)/θ n)
  have hf (n) : Integrable (f n) μ := by
    have hh := (hx.sub (memLp_const (∫ r, X r ∂μ))).integrable_mul ((hy n).sub hx)
    simp only [f,← mul_div_assoc]
    exact hh.div_const _
  have hh : Tendsto (fun n => (variance (Y n) μ - variance X μ)/θ n -
      2 * (∫ z, f n z ∂μ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (show Tendsto
      (fun n => |θ n| * (∫ z, C z ^ 2 ∂μ)) atTop (𝓝 0) by simpa using (ht.abs.mul_const (∫ z, C z ^ 2 ∂μ)))
    rw [Real.norm_eq_abs]
    exact variance_defect (hn n) hx (hy n) hi (hc n)
  have hm := hh.add (hl.const_mul 2)
  rw [zero_add] at hm
  refine hm.congr fun n => ?_
  change _ - 2 * (∫ z, f n z ∂μ) + 2 * (∫ z in E, f n z ∂μ) =
    _ - 2 * (∫ z in Eᶜ, f n z ∂μ)
  rw [← integral_add_compl hE (hf n)]
  ring

end Critical.Shield.Method.Vary.ShapeGauges
end