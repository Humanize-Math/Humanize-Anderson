import Critical.AnnulusFreeVarianceTerm

/-! Independence leaves a second moment multiplied by a moment of the
other terms in the sum. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 420000
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y S : Ω → ℝ} {M T B D E : ℝ} {F : ι → Ω → ℝ}

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem mean_pow_le {p : ℕ} (hp : p ≠ 0) (he : Even p)
    (hx : MemLp X (p:ℝ≥0∞) μ) :
    (∫ z, X z^p ∂μ) ≤ (eLpNorm X p μ).toReal^p := by
  rw [hx.eLpNorm_eq_integral_rpow_norm (Nat.cast_ne_zero.mpr hp) (by simp)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast,Real.norm_eq_abs,he.pow_abs]
  have ha : 0 ≤ ∫ z, X z^p ∂μ := integral_nonneg fun _ => he.pow_nonneg _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _),← Real.rpow_mul_natCast ha,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp : (p:ℝ) ≠ 0),Real.rpow_one]

theorem variance_pair (hx : MemLp X 128 μ) (hy : MemLp Y 128 μ)
    (hi : IndepFun X Y μ) (hm : (∫ z, X z ∂μ) = 0)
    (ht : (eLpNorm X 2 μ).toReal ≤ T) (hu : cost μ Y ≤ M) :
    (∫ z, X z * Y z ^ 127 ∂μ) = 0 ∧
    (∫ z, X z ^ 2 * Y z ^ 126 ∂μ) ≤ T^2*M^126 := by
  have hh (k : ℕ) : AEStronglyMeasurable (fun z => Y z ^ k) μ :=
    (hy.1.aemeasurable.pow_const k).aestronglyMeasurable
  constructor
  · have hh' : IndepFun X (fun z => Y z ^ 127) μ :=
      hi.comp measurable_id (measurable_id.pow_const (127:ℕ))
    rw [hh'.integral_mul' hx.1 (hh 127),hm,zero_mul]
  have hxy : IndepFun (fun z => X z ^ 2) (fun z => Y z ^ 126) μ :=
    hi.comp (measurable_id.pow_const (2:ℕ)) (measurable_id.pow_const (126:ℕ))
  rw [hxy.integral_mul' (hx.1.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable (hh 126)]
  have he : Even (126:ℕ) := by decide
  refine mul_le_mul ?_ ?_ (integral_nonneg fun _ => he.pow_nonneg _) (sq_nonneg _)
  · refine (mean_pow_le (p:=2) (by decide) (by decide)
      (hx.mono_exponent (by norm_num))).trans ?_
    push_cast
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg ht _
  refine (mean_pow_le (p:=126) (by decide) he (hy.mono_exponent (by norm_num))).trans ?_
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    ((ENNReal.toReal_mono hy.2.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hy.1)).trans hu) _

end Critical.Tangent.FreeSum
