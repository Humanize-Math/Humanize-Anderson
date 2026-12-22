import Critical.MeterMomentGap

noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {μ : Measure Z} [IsProbabilityMeasure μ] {ν : Measure Y}
    {X : Z → ℝ} {F : Y → ℝ} {B : ℝ}

theorem FourthBound.of_sixteen (hi : Integrable X μ) (hb : 0 ≤ B)
    (h : eLpNorm (fun z => |centered μ X z|) 16 μ ≤ ENNReal.ofReal B) :
    FourthBound μ X (B^4) := by
  have hm : AEStronglyMeasurable (centered μ X) μ :=
    hi.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hh : eLpNorm (centered μ X) ((4:ℕ):ℝ≥0∞) μ ≤ ENNReal.ofReal B := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num :
      ((4:ℕ):ℝ≥0∞) ≤ 16) hm).trans ?_
    simpa only [← Real.norm_eq_abs,eLpNorm_norm] using h
  have hf : MemLp (centered μ X) ((4:ℕ):ℝ≥0∞) μ := ⟨hm,hh.trans_lt ENNReal.ofReal_lt_top⟩
  have hs : MemLp (centered μ X) ((2:ℕ):ℝ≥0∞) μ := hf.mono_exponent (by norm_num)
  refine ⟨hi,?_,?_,?_⟩
  · simpa only [Real.norm_eq_abs,sq_abs] using hs.integrable_norm_pow (by decide)
  · simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using
      hf.integrable_norm_pow (by decide)
  have hx := pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hb hh) 4
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)] at hx
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at hx
  have hp : 0 ≤ ∫ z, ‖centered μ X z‖^4 ∂μ := integral_nonneg (fun _ => by positivity)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hp _),← Real.rpow_mul_natCast hp,
    inv_mul_cancel₀ (by norm_num : ((4:ℕ):ℝ) ≠ 0),Real.rpow_one] at hx
  simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using hx

omit [IsProbabilityMeasure μ] in
theorem FourthBound.transfer (h : FourthBound μ X B) (hl : IdentDistrib X F μ ν) :
    FourthBound ν F B := by
  have he (k : ℕ) : IdentDistrib (fun z => centered μ X z ^ k)
      (fun z => centered ν F z ^ k) μ ν := by
    unfold centered
    rw [hl.integral_eq]
    exact hl.comp (show Measurable (fun x : ℝ => (x - ∫ r, F r ∂ν)^k) by fun_prop)
  exact ⟨hl.integrable_snd h.integrable,(he 2).integrable_snd h.second,
    (he 4).integrable_snd h.fourth,(he 4).integral_eq.symm.le.trans h.bound⟩

end Critical.Shield.Alarm.Mass.Force
