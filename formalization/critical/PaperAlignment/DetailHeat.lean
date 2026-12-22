import Critical.Radial
import Critical.MeterRatios

/-! Scale factors and the two elementary radial subtractions in Appendix D. -/
noncomputable section
namespace Critical.TwoLoop
open Set Real MeasureTheory
set_option maxHeartbeats 600000

theorem joined_powers {r : ℝ} (hr : 0 < r) (j : ℤ) :
    r^(4-2*j) * r^(-2:ℤ) * r^(2*j-2) = 1 := by
  rw [← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne',
    show 4-2*j+ -2+(2*j-2) = 0 by ring, zpow_zero]

theorem split_powers {r : ℝ} (hr : 0 < r) {j k l : ℤ} (h : k+l = j+1) :
    r^(4-2*j) * r^(2*k-4) * r^(2*l-4) * r^(2:ℤ) = 1 := by
  rw [← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne',
    show 4-2*j+(2*k-4)+(2*l-4)+2 = 0 by linarith, zpow_zero]

/-- At distances beyond the larger radius, retain either two or four
small powers of the ratio in the eighth-order weight. -/
theorem exterior_weight {r R h : ℝ} (hr : 0 < r) (hR : r ≤ R) (hh : R ≤ h)
    {m : ℕ} (hm : m ≤ 8) :
    (1+h/R)^8 ≤ 256 * (r/R)^m * (1+h/r)^8 := by
  have hp := hr.trans_le hR
  have hx : 1 ≤ h/R := (le_div_iff₀ hp).mpr (by simpa using hh)
  have hy : 0 ≤ h/r := div_nonneg (hp.le.trans hh) hr.le
  have hz : (r/R)^8 ≤ (r/R)^m :=
    pow_le_pow_of_le_one (div_nonneg hr.le hp.le) ((div_le_one hp).mpr hR) hm
  have hbase : 1+h/R ≤ 2*(r/R)*(1+h/r) := by
    have he : r/R*(h/r) = h/R := by field_simp; ring
    linarith [div_pos hr hp]
  calc
    _ ≤ (2*(r/R)*(1+h/r))^8 := pow_le_pow_left₀ (by linarith) hbase _
    _ = 256*(r/R)^8*(1+h/r)^8 := by rw [mul_pow,mul_pow]; norm_num
    _ ≤ _ := by gcongr

theorem radialK_continuous : Continuous radialK := by
  have he : radialK = fun x : ℝ => ∫ u in (0:ℝ)..1, exp (-u*x) := by
    ext x
    rw [radialK, intervalIntegral.integral_of_le zero_le_one]
  rw [he]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem radialK_zero : radialK 0 = 1 := by
  rw [radialK, ← intervalIntegral.integral_of_le zero_le_one]
  simp

theorem radialK_deviation {x : ℝ} (hx : 0 ≤ x) : |radialK x-1| ≤ x/2 := by
  have hi := (show Continuous (fun u : ℝ => exp (-u*x)) by fun_prop).intervalIntegrable (μ := volume) 0 1
  have hc : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
  have hm := (show Continuous (fun u : ℝ => u*x) by fun_prop).intervalIntegrable (μ := volume) 0 1
  have hu : radialK x ≤ 1 := by
    have h := intervalIntegral.integral_mono_on zero_le_one hi hc
      (fun u hu => exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1) hx))
    simpa [radialK,intervalIntegral.integral_of_le zero_le_one] using h
  have hl := intervalIntegral.integral_mono_on zero_le_one (hc.sub hm) hi
    (fun u _ => show 1 - u*x ≤ exp (-u*x) by linarith [Real.add_one_le_exp (-u*x)])
  rw [intervalIntegral.integral_sub hc hm, intervalIntegral.integral_mul_const,
    integral_id,intervalIntegral.integral_const] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  rw [radialK, ← intervalIntegral.integral_of_le zero_le_one]
  norm_num at hl ⊢
  linarith

theorem radialK_primitive {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, (radialK t-exp (-t))/t) = 1-radialK x := by
  have hi : IntervalIntegrable (fun t => (radialK t-exp (-t))/t) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    have hm : Measurable (fun t => (radialK t-exp (-t))/t) :=
      (radialK_continuous.measurable.sub (by fun_prop)).div measurable_id
    refine (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1]
    have hk := abs_le.mp (radialK_deviation ht.1.le)
    have h₁ := Real.add_one_le_exp (-t)
    have h₂ := exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.1]⟩
  have hd : ∀ t ∈ Ioo (0:ℝ) x,
      HasDerivAt (fun u => 1-radialK u) ((radialK t-exp (-t))/t) t := by
    intro t ht
    have hn := ht.1.ne'
    have h := ((((hasDerivAt_id' t).neg.exp.const_sub 1).div (hasDerivAt_id' t) hn).const_sub 1)
    have he : (fun u => 1-radialK u) =ᶠ[nhds t] (fun u => 1-(1-exp (-u))/u) := by
      filter_upwards [lt_mem_nhds ht.1] with u hu
      rw [radialK_eq hu.ne']
    rw [radialK_eq hn]
    convert h.congr_of_eventuallyEq he using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (continuous_const.sub radialK_continuous).continuousOn hd hi,radialK_zero]
  ring

end Critical.TwoLoop
