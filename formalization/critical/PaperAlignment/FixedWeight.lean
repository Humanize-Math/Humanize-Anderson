import PaperAlignment.FixedVariance

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open MeasureTheory ProbabilityTheory Filter Topology
set_option maxHeartbeats 420000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {F X Y : Z → ℝ} {K U ε t : ℝ}

theorem secant_shift (hF : Measurable F) (hk : 0 ≤ K) (hf : ∀ z, |F z| ≤ K)
    (ht : 0 < t) (hu : 0 ≤ U) (hc : K * U ≤ ε)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (h : (∫ z, (X z - Y z)^2 ∂μ) ≤ U^2*t^2)
    (ha : |∫ z, F z*(X z/t) ∂μ| ≤ ε) :
    |∫ z, F z*(Y z/t) ∂μ| ≤ 2*ε := by
  have hm := mixed_small (x:=X-Y) hk hf (mul_nonneg hu ht.le) (hX.sub hY)
    (by rw [mul_pow]; exact h)
  have hi : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable K
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hf z)
  have hx : Integrable (fun z => F z * X z) μ := hi.integrable_mul hX
  have hy : Integrable (fun z => F z * Y z) μ := hi.integrable_mul hY
  simp only [Pi.sub_apply,mul_sub,integral_sub hx hy] at hm
  simp only [← mul_div_assoc,integral_div,abs_div,abs_of_pos ht,div_le_iff₀ ht] at ha ⊢
  have hc' := mul_le_mul_of_nonneg_right hc ht.le
  rw [← mul_assoc] at hm
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (hm.trans hc'),abs_le.mp ha]

end Critical.Shield.Method.Vary.Gauge.Shot
