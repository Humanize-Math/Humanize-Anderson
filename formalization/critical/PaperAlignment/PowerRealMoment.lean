import Critical.AnnulusFreeSum

/-! Moment order is independent of the number of cells in a mesh. -/
noncomputable section
namespace Critical.Tangent.FreeSum.RealOrder
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 620000

def lower (q : ℝ) := |q|+2
def oddPower (q : ℝ) := lower q + 1
def power (q : ℝ) := oddPower q + 1
def order (q : ℝ) := ENNReal.ofReal (power q)
def coeff (q : ℝ) : ℝ := 2 * oddPower q

theorem lower_pos (q : ℝ) : 0 < lower q := by unfold lower;positivity
theorem odd_pos (q : ℝ) : 0 < oddPower q := by unfold oddPower lower;positivity
theorem power_pos (q : ℝ) : 0 < power q := by unfold power oddPower lower;positivity
theorem order_ne (q : ℝ) : order q ≠ 0 := (ENNReal.ofReal_pos.mpr (power_pos q)).ne'
theorem order_lt (q : ℝ) : order q ≠ ⊤ := ENNReal.ofReal_ne_top
theorem order_real (q : ℝ) : (order q).toReal = power q := ENNReal.toReal_ofReal (power_pos q).le
theorem order_eq (q : ℝ) : power q = |q|+4 := by unfold power oddPower lower;ring
theorem order_ge (q : ℝ) : 1 ≤ order q := by
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
    (show 1 ≤ power q by rw [order_eq];linarith only [abs_nonneg q])

def test (q : ℝ) (x : ℝ) := x * |x|^(lower q)
theorem test_measurable (q : ℝ) : Measurable (test q) := by
  have ha : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
  exact measurable_id.mul (ha.pow_const (lower q))
theorem test_order (q : ℝ) (x : ℝ) : |x|^(power q) = x*test q x := by
  rw [show power q = 2+lower q by unfold power oddPower;ring,
    Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (lower_pos q).le,
    Real.rpow_two,sq_abs,sq,mul_assoc]
  rfl
theorem coeff_ge (q : ℝ) : 1 ≤ coeff q := by
  unfold coeff oddPower;linarith only [lower_pos q]
theorem coeff_nn (q : ℝ) : 0 ≤ coeff q := zero_le_one.trans (coeff_ge q)

variable {q : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {k : ℝ}

def cost (q : ℝ) (μ : Measure Ω) (X : Ω → ℝ) : ℝ := (eLpNorm X (order q) μ).toReal
theorem cost_nn (q : ℝ) (μ : Measure Ω) (X : Ω → ℝ) : 0 ≤ cost q μ X := ENNReal.toReal_nonneg


theorem mem_power (hx : MemLp X (order q) μ) (hk : 0 < k) :
    MemLp (fun z => ‖X z‖ ^ k) ((order q) / ENNReal.ofReal k) μ := by
  have hh := (memLp_norm_rpow_iff (p:=order q) hx.1 (ENNReal.ofReal_pos.mpr hk).ne'
    ENNReal.ofReal_ne_top).mpr hx
  rwa [ENNReal.toReal_ofReal hk.le] at hh

theorem power_exact (q : ℝ) (μ : Measure Ω) (X : Ω → ℝ) (hk : 0 < k) :
    eLpNorm (fun z => ‖X z‖ ^ k) (order q / ENNReal.ofReal k) μ =
      eLpNorm X (order q) μ ^ k := by
  have hh := eLpNorm_norm_rpow (p:=order q/ENNReal.ofReal k) (μ:=μ) X hk
  rwa [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top] at hh

theorem cost_power (hx : MemLp X (order q) μ) :
    cost q μ X ^ (power q) = ∫ z, |X z| ^ (power q) ∂μ := by
  have hi : 0 ≤ ∫ z, ‖X z‖^power q ∂μ := integral_nonneg (fun _ => by positivity)
  rw [cost,hx.eLpNorm_eq_integral_rpow_norm (order_ne q) (order_lt q),order_real,
    ENNReal.toReal_ofReal (by positivity),← Real.rpow_mul hi,
    inv_mul_cancel₀ (power_pos q).ne',Real.rpow_one]
  simp only [Real.norm_eq_abs]

theorem cost_smul (q : ℝ) (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) :
    cost q μ (fun z => a*X z) = |a| * cost q μ X := by
  change (eLpNorm (a • X) (order q) μ).toReal = _
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,← ofReal_norm_eq_enorm,
    ENNReal.toReal_ofReal (norm_nonneg _),Real.norm_eq_abs]
  rfl

private theorem covers {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=power q) :
    (order q / ENNReal.ofReal a).HolderTriple (order q / ENNReal.ofReal b) 1 := by
  constructor
  rw [ENNReal.inv_div (.inr (order_lt q)) (.inr (order_ne q)),
    ENNReal.inv_div (.inr (order_lt q)) (.inr (order_ne q)),← ENNReal.add_div,
    ← ENNReal.ofReal_add ha hb,h,← show order q = ENNReal.ofReal (power q) from rfl,
    ENNReal.div_self (order_ne q) (order_lt q), inv_one]

theorem integrable_pair (hx : MemLp X (order q) μ) (hy : MemLp Y (order q) μ) :
    Integrable (fun z => X z * test q (Y z)) μ := by
  have h : MemLp (fun z => test q (Y z)) (order q / ENNReal.ofReal (oddPower q)) μ := by
    refine (mem_power hy (odd_pos q)).mono'
      (((test_measurable q).comp_aemeasurable hy.1.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, Real.norm_eq_abs,test,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ |Y z| ^ lower q),oddPower,Real.rpow_add_of_nonneg (abs_nonneg _) (lower_pos q).le
      zero_le_one, Real.rpow_one,mul_comm]
  haveI : (order q).HolderTriple (order q/ENNReal.ofReal (oddPower q)) 1 := by
    simpa only [ENNReal.ofReal_one,div_one] using
      covers zero_le_one (odd_pos q).le (show 1+oddPower q = power q by rw [add_comm]; rfl)
  exact hx.integrable_mul h

theorem mixed (hx : MemLp X (order q) μ) (hy : MemLp Y (order q) μ) :
    Integrable (fun z => X z ^ 2 * ‖Y z‖ ^ (lower q)) μ ∧
    (∫ z, X z ^ 2 * ‖Y z‖ ^ (lower q) ∂μ) ≤ cost q μ X ^ 2 * cost q μ Y ^ (lower q) := by
  haveI := covers (by norm_num : (0:ℝ) ≤ 2) (lower_pos q).le
    (show 2 + lower q = power q by unfold power oddPower;ring)
  have ha := mem_power hx (show (0:ℝ) < 2 by norm_num)
  have hb := mem_power hy (lower_pos q)
  have he := power_exact q μ X (show (0:ℝ) < 2 by norm_num)
  have hf := power_exact q μ Y (lower_pos q)
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at ha he
  have ht := ha.integrable_mul hb
  refine ⟨ht,?_⟩
  have hp := eLpNorm_smul_le_mul_eLpNorm (p:=(order q)/ENNReal.ofReal 2)
    (q:=(order q)/ENNReal.ofReal (lower q)) (r:=1) hb.1 ha.1
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ha.2.ne hb.2.ne) hp
  rw [ENNReal.toReal_mul,he,hf,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,Real.rpow_two,
    eLpNorm_one_eq_lintegral_enorm] at hn
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    ((integral_norm_eq_lintegral_enorm ht.1).trans_le hn))

end Critical.Tangent.FreeSum.RealOrder
end
