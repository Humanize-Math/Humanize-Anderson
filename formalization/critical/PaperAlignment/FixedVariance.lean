import Critical.ClockDiagonalVariance

/-! A variance estimate with a genuinely fixed reference. Only the
weighted difference quotient needs to be small. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open MeasureTheory ProbabilityTheory Filter Topology
set_option maxHeartbeats 420000

private theorem exact_variance {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {x y z : Z → ℝ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hz : MemLp z 2 μ) {t : ℝ} (ht : t ≠ 0) :
    variance y μ - variance z μ =
      2*t*(∫ s, (x s - ∫ r, x r ∂μ) * ((y s-z s)/t) ∂μ) +
        (variance (y-x) μ - variance (z-x) μ) := by
  let a := ∫ r, x r ∂μ
  have hi := hx.integrable (by norm_num)
  have hj := hy.integrable (by norm_num)
  have hk := hz.integrable (by norm_num)
  have h₀ : (fun s => 2*t*((x s-a)*((y s-z s)/t))) =
      fun s => (y s^2-z s^2)-((y s-x s)^2-(z s-x s)^2)-2*a*(y s-z s) := by
    funext s
    field_simp
    ring
  have h₁ := hy.integrable_sq.sub hz.integrable_sq
  have h₂ := (hy.sub hx).integrable_sq.sub (hz.sub hx).integrable_sq
  change _ = 2*t*(∫ s, (x s-a)*((y s-z s)/t) ∂μ) + _
  erw [← integral_const_mul,h₀,integral_sub (h₁.sub h₂) ((hj.sub hk).const_mul _),
    integral_sub h₁ h₂,integral_sub hy.integrable_sq hz.integrable_sq,
    integral_sub (hy.sub hx).integrable_sq (hz.sub hx).integrable_sq,
    integral_const_mul,integral_sub hj hk,variance_def' hy,variance_def' hz,
    variance_def' (hy.sub hx),variance_def' (hz.sub hx)]
  simp only [Pi.pow_apply,Pi.sub_apply,integral_sub hj hi,integral_sub hk hi,a]
  ring


variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {x : Z → ℝ} {Y Q R : ℝ → Z → ℝ} {C ε : ℝ}

theorem mixed_small {F : Z → ℝ} {K U : ℝ}
    (hk : 0 ≤ K) (hf : ∀ z, |F z| ≤ K)
    (hu : 0 ≤ U) (hX : MemLp x 2 μ) (hc : (∫ z, (x z)^2 ∂μ) ≤ U^2) :
    |∫ z, F z*x z ∂μ| ≤ K * U := by
  have he := variance_nonneg (fun z => |x z|) μ
  rw [variance_def' (show MemLp (fun z => |x z|) 2 μ from hX.abs)] at he
  simp only [Pi.pow_apply,sq_abs] at he
  have hi := (hX.integrable (by norm_num)).abs
  have hh : (∫ z, |x z| ∂μ) ≤ U :=
    (sq_le_sq₀ (integral_nonneg (fun _ => abs_nonneg _)) hu).mp ((sub_nonneg.mp he).trans hc)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hk)
  rw [←integral_const_mul,←Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hi.const_mul K) (.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hf z) (abs_nonneg _))

theorem fixed_variance (hx : MemLp x 2 μ) (hε : 0 < ε)
    (hy : ∀ᶠ u in 𝓝[>] (0:ℝ), MemLp (Y u) 2 μ ∧
       (∫ z, (Y u z - x z)^2 ∂μ) ≤ C*u^2)
    (hm : ∀ᶠ u in 𝓝[>] (0:ℝ),
        |∫ z, (x z - ∫ r, x r ∂μ) * ((Y u z - x z)/u) ∂μ| ≤ ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), |variance (Y u) μ - variance x μ| ≤ 3*ε*u := by
  have hn : ∀ᶠ u in 𝓝 (0:ℝ), C*u < ε :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds
      (show C*id 0 < ε by simpa using hε))
  filter_upwards [hy,hm,hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hf h hpos
  have ht : 0 < u := hpos
  have hh : variance (Y u-x) μ ≤ ε*u :=
    (variance_le_expectation_sq (hu.1.sub hx).aestronglyMeasurable).trans
      (hu.2.trans (by rw [sq,←mul_assoc]; exact mul_le_mul_of_nonneg_right h.le ht.le))
  rw [exact_variance hx hu.1 hx ht.ne',sub_self,variance_zero,sub_zero]
  refine (abs_add_le ..).trans ((add_le_add ?_ ?_).trans_eq
    (by ring : 2*u*ε+ε*u = 3*ε*u))
  · rw [abs_mul,abs_of_pos (by positivity : 0 < 2*u)]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  rwa [abs_of_nonneg (variance_nonneg _ _)]

end Critical.Shield.Method.Vary.Gauge.Shot
