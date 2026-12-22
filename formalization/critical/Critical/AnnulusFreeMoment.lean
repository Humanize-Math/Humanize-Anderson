import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Even moments of finite sums. The estimate uses cancellation against
the sum with a single entry removed, so it also applies to random
coefficients measurable with respect to the other inputs. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 440000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {k : ℕ}

def cost (μ : Measure Ω) (X : Ω → ℝ) : ℝ := (eLpNorm X 128 μ).toReal

theorem cost_nn (μ : Measure Ω) (X : Ω → ℝ) : 0 ≤ cost μ X := ENNReal.toReal_nonneg

theorem mem_power (hx : MemLp X 128 μ) (hk : k ≠ 0) :
    MemLp (fun z => X z ^ k) (128 / (k:ℝ≥0∞)) μ := by
  apply (memLp_norm_iff ((hx.1.aemeasurable.pow_const k).aestronglyMeasurable)).mp
  have hh := (memLp_norm_rpow_iff (p:=128) hx.1 (Nat.cast_ne_zero.mpr hk)
    (ENNReal.natCast_ne_top k)).mpr hx
  simpa only [norm_pow, ENNReal.toReal_natCast, Real.rpow_natCast] using hh

theorem power_exact (μ : Measure Ω) (X : Ω → ℝ) (hk : k ≠ 0) :
    eLpNorm (fun z => X z ^ k) (128 / (k:ℝ≥0∞)) μ = eLpNorm X 128 μ ^ k := by
  rw [← eLpNorm_norm]
  have hu : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hh := eLpNorm_norm_rpow (p:=128/(k:ℝ≥0∞)) (μ:=μ) X hu
  rw [ENNReal.ofReal_natCast,ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hk)
    (ENNReal.natCast_ne_top k),ENNReal.rpow_natCast] at hh
  simpa only [Real.rpow_natCast,norm_pow] using hh

theorem cost_power (hx : MemLp X 128 μ) :
    cost μ X ^ 128 = ∫ z, X z ^ 128 ∂μ := by
  have hm := mem_power hx (show (128:ℕ) ≠ 0 by decide)
  have he := power_exact μ X (show (128:ℕ) ≠ 0 by decide)
  norm_num [ENNReal.div_self] at he
  rw [cost,← ENNReal.toReal_pow,← he,eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hm.1]
  simp only [norm_pow,Real.norm_eq_abs,(show Even (128:ℕ) by decide).pow_abs]

theorem cost_smul (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) :
    cost μ (fun z => a*X z) = |a| * cost μ X := by
  change (eLpNorm (a • X) 128 μ).toReal = _
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,← ofReal_norm_eq_enorm,
    ENNReal.toReal_ofReal (norm_nonneg _),Real.norm_eq_abs]
  rfl

private theorem covers : (128/2:ℝ≥0∞).HolderTriple (128/126) 1 := by
  constructor
  norm_num [ENNReal.inv_div]
  rw [← ENNReal.add_div]
  norm_num [ENNReal.div_self]

theorem integrable_pair (hx : MemLp X 128 μ) (hy : MemLp Y 128 μ) :
    Integrable (fun z => X z * Y z ^ 127) μ := by
  have h := mem_power hy (show (127:ℕ) ≠ 0 by decide)
  norm_num at h
  haveI : (128:ℝ≥0∞).HolderTriple (128/127) 1 := by
    constructor
    norm_num [ENNReal.inv_div]
    rw [← one_div,← ENNReal.add_div]
    norm_num [ENNReal.div_self]
  exact hx.integrable_mul h

theorem mixed (hx : MemLp X 128 μ) (hy : MemLp Y 128 μ) :
    Integrable (fun z => X z ^ 2 * Y z ^ 126) μ ∧
    (∫ z, X z ^ 2 * Y z ^ 126 ∂μ) ≤ cost μ X ^ 2 * cost μ Y ^ 126 := by
  haveI := covers
  have ha := mem_power hx (show (2:ℕ) ≠ 0 by decide)
  have hb := mem_power hy (show (126:ℕ) ≠ 0 by decide)
  have he := power_exact μ X (show (2:ℕ) ≠ 0 by decide)
  have hf := power_exact μ Y (show (126:ℕ) ≠ 0 by decide)
  norm_num at ha hb he hf
  have ht := ha.integrable_mul hb
  refine ⟨ht,?_⟩
  have hp := eLpNorm_smul_le_mul_eLpNorm (p:=128/2) (q:=128/126) (r:=1) hb.1 ha.1
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ha.2.ne hb.2.ne) hp
  rw [ENNReal.toReal_mul,he,hf,ENNReal.toReal_pow,ENNReal.toReal_pow,
    eLpNorm_one_eq_lintegral_enorm] at hn
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    ((integral_norm_eq_lintegral_enorm ht.1).trans_le hn))

end Critical.Tangent.FreeSum
