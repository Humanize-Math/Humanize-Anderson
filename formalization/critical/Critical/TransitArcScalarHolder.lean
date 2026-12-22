import FixedMass.CumulantIndependentSplit

noncomputable section
namespace Critical.Tangent.Cubic.Ordered.Mixed
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Classical
set_option maxHeartbeats 370000

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

/-- Add one constant factor to fill any unused Hölder exponent. -/
theorem weighted (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) :
    (∫⁻ ω, ∏ i, f i ω ^ p i ∂μ) ≤ ∏ i, (∫⁻ ω, f i ω ∂μ) ^ p i := by
  let g : Option ι → Ω → ℝ≥0∞ := fun i => i.elim (fun _ => 1) f
  let q : Option ι → ℝ := fun i => i.elim (1-∑ j, p j) p
  have he : ∑ i, q i = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  have hn : ∀ i, 0 ≤ q i := by
    rintro (_|i)
    · exact sub_nonneg.mpr hs
    exact hp i
  have hm : ∀ i, AEMeasurable (g i) μ := by
    rintro (_|i)
    · exact aemeasurable_const
    exact hf i
  have hh := ENNReal.lintegral_prod_norm_pow_le (μ:=μ) Finset.univ
    (f:=g) (fun i _ => hm i) (p:=q) he (fun i _ => hn i)
  simpa only [Fintype.prod_option,g,q,Option.elim_none,Option.elim_some,
    lintegral_const,measure_univ,mul_one,ENNReal.one_rpow,one_mul] using hh

structure Admissible (k : ι → ℕ) : Prop where
  pos : ∀ i, 0 < k i
  sum : ∑ i, (k i : ℝ)⁻¹ ≤ 1

variable {k : ι → ℕ}

theorem mixed (h : Admissible k) (X : ι → Ω → ℂ) (hx : ∀ i, AEStronglyMeasurable (X i) μ) :
    (∫⁻ ω, ‖∏ i, X i ω‖ₑ ∂μ) ≤ ∏ i, eLpNorm (X i) (k i) μ := by
  have hp (i) : 0 < (k i : ℝ) := by exact_mod_cast h.pos i
  have he (i) (z : ℝ≥0∞) : (z ^ (k i : ℝ)) ^ (k i : ℝ)⁻¹ = z := by
    rw [← ENNReal.rpow_mul,mul_inv_cancel₀ (hp i).ne',ENNReal.rpow_one]
  have hh := weighted (fun i ω => ‖X i ω‖ₑ ^ (k i : ℝ))
    (fun i => (hx i).enorm.pow_const _) (fun i => (k i : ℝ)⁻¹)
    (fun i => inv_nonneg.mpr (hp i).le) h.sum
  simp_rw [he] at hh
  have hm (i) : (∫⁻ ω, ‖X i ω‖ₑ ^ (k i : ℝ) ∂μ) ^ (k i : ℝ)⁻¹ =
      eLpNorm (X i) (k i) μ := by
    have hn : (k i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (h.pos i).ne'
    rw [eLpNorm_eq_lintegral_rpow_enorm hn (by simp), ENNReal.toReal_natCast, one_div]
  have he' (ω : Ω) : ‖∏ i, X i ω‖ₑ = ∏ i, ‖X i ω‖ₑ := by
    rw [← ofReal_norm_eq_enorm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    simp only [ofReal_norm_eq_enorm]
  simp_rw [hm] at hh
  simp_rw [he']
  exact hh

end Critical.Tangent.Cubic.Ordered.Mixed
