import Critical.AnnulusFreeSum

/-! Moment order is independent of the number of cells in a mesh. -/
noncomputable section
namespace Critical.Tangent.FreeSum.NaturalOrder
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 620000

def lower (q : ℕ) := q+2
def oddPower (q : ℕ) := lower q + 1
def order (q : ℕ) := oddPower q + 1
def coeff (q : ℕ) : ℝ := 2 * (oddPower q:ℝ)
theorem order_ne (q : ℕ) : order q ≠ 0 := Nat.succ_ne_zero _
theorem odd_ne (q : ℕ) : oddPower q ≠ 0 := Nat.succ_ne_zero _
theorem lower_ne (q : ℕ) : lower q ≠ 0 := by unfold lower; omega
theorem order_eq (q : ℕ) : order q = q + 4 := by unfold order oddPower lower; omega
def test (q : ℕ) (x : ℝ) := x * |x|^(lower q)
theorem test_measurable (q : ℕ) : Measurable (test q) := by unfold test; fun_prop
theorem test_order (q : ℕ) (x : ℝ) : |x|^(order q) = x*test q x := by
  rw [order,oddPower,pow_succ',pow_succ',←mul_assoc,←sq,sq_abs,sq,mul_assoc]
  rfl
theorem order_ge (q : ℕ) : 1 ≤ (order q:ℝ≥0∞) := by
  exact_mod_cast Nat.pos_of_ne_zero (order_ne q)
theorem coeff_ge (q : ℕ) : 1 ≤ coeff q := by
  have h : (1:ℝ) ≤ oddPower q := by exact_mod_cast Nat.pos_of_ne_zero (odd_ne q)
  unfold coeff
  linarith
theorem coeff_nn (q : ℕ) : 0 ≤ coeff q := zero_le_one.trans (coeff_ge q)

variable {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {k : ℕ}

def cost (q : ℕ) (μ : Measure Ω) (X : Ω → ℝ) : ℝ := (eLpNorm X (order q) μ).toReal
theorem cost_nn (q : ℕ) (μ : Measure Ω) (X : Ω → ℝ) : 0 ≤ cost q μ X := ENNReal.toReal_nonneg

theorem mem_power (hx : MemLp X (order q) μ) (hk : k ≠ 0) :
    MemLp (fun z => X z ^ k) ((order q) / (k:ℝ≥0∞)) μ := by
  apply (memLp_norm_iff ((hx.1.aemeasurable.pow_const k).aestronglyMeasurable)).mp
  have hh := (memLp_norm_rpow_iff (p:=(order q)) hx.1 (Nat.cast_ne_zero.mpr hk)
    (ENNReal.natCast_ne_top k)).mpr hx
  simpa only [norm_pow, ENNReal.toReal_natCast, Real.rpow_natCast] using hh

theorem power_exact (q : ℕ) (μ : Measure Ω) (X : Ω → ℝ) (hk : k ≠ 0) :
    eLpNorm (fun z => X z ^ k) ((order q) / (k:ℝ≥0∞)) μ = eLpNorm X (order q) μ ^ k := by
  rw [← eLpNorm_norm]
  have hu : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hh := eLpNorm_norm_rpow (p:=(order q)/(k:ℝ≥0∞)) (μ:=μ) X hu
  rw [ENNReal.ofReal_natCast,ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hk)
    (ENNReal.natCast_ne_top k),ENNReal.rpow_natCast] at hh
  simpa only [Real.rpow_natCast,norm_pow] using hh

theorem cost_power (hx : MemLp X (order q) μ) :
    cost q μ X ^ (order q) = ∫ z, |X z| ^ (order q) ∂μ := by
  have hm := mem_power hx (order_ne q)
  have he := power_exact q μ X (order_ne q)
  rw [ENNReal.div_self (Nat.cast_ne_zero.mpr (order_ne q)) (ENNReal.natCast_ne_top _)] at he
  rw [cost,← ENNReal.toReal_pow,← he,eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hm.1]
  simp only [norm_pow,Real.norm_eq_abs]

theorem cost_smul (q : ℕ) (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) :
    cost q μ (fun z => a*X z) = |a| * cost q μ X := by
  change (eLpNorm (a • X) (order q) μ).toReal = _
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,← ofReal_norm_eq_enorm,
    ENNReal.toReal_ofReal (norm_nonneg _),Real.norm_eq_abs]
  rfl

private theorem covers {a b k : ℕ} (h : a+b=k) (hk:k≠0) :
    ((k:ℝ≥0∞)/a).HolderTriple ((k:ℝ≥0∞)/b) 1 := by
  constructor
  rw [ENNReal.inv_div, ENNReal.inv_div,← ENNReal.add_div,← Nat.cast_add,h,
    ENNReal.div_self (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top _), inv_one] <;> simp [hk]

theorem integrable_pair (hx : MemLp X (order q) μ) (hy : MemLp Y (order q) μ) :
    Integrable (fun z => X z * test q (Y z)) μ := by
  have h : MemLp (fun z => test q (Y z)) ((order q:ℝ≥0∞)/oddPower q) μ := by
    refine (mem_power hy (odd_ne q)).norm.mono'
      (((test_measurable q).comp_aemeasurable hy.1.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with z
    simp [Real.norm_eq_abs,test,oddPower,pow_succ',abs_mul,abs_pow]
  haveI : (order q:ℝ≥0∞).HolderTriple ((order q:ℝ≥0∞)/oddPower q) 1 := by
    simpa only [Nat.cast_one,div_one] using
      covers (show 1+oddPower q = order q by rw [add_comm]; rfl) (order_ne q)
  exact hx.integrable_mul h

theorem mixed (hx : MemLp X (order q) μ) (hy : MemLp Y (order q) μ) :
    Integrable (fun z => X z ^ 2 * ‖Y z‖ ^ (lower q)) μ ∧
    (∫ z, X z ^ 2 * ‖Y z‖ ^ (lower q) ∂μ) ≤ cost q μ X ^ 2 * cost q μ Y ^ (lower q) := by
  haveI := covers (show 2 + lower q = order q by unfold order oddPower; omega) (order_ne q)
  have ha := mem_power hx (show (2:ℕ) ≠ 0 by decide)
  have hb := mem_power hy.norm (lower_ne q)
  have he := power_exact q μ X (show (2:ℕ) ≠ 0 by decide)
  have hf := power_exact q μ (fun z => ‖Y z‖) (lower_ne q)
  rw [eLpNorm_norm] at hf
  have ht := ha.integrable_mul hb
  refine ⟨ht,?_⟩
  have hp := eLpNorm_smul_le_mul_eLpNorm (p:=(order q)/(2:ℕ)) (q:=(order q)/(lower q)) (r:=1) hb.1 ha.1
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ha.2.ne hb.2.ne) hp
  rw [ENNReal.toReal_mul,he,hf,ENNReal.toReal_pow,ENNReal.toReal_pow,
    eLpNorm_one_eq_lintegral_enorm] at hn
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    ((integral_norm_eq_lintegral_enorm ht.1).trans_le hn))

end Critical.Tangent.FreeSum.NaturalOrder




