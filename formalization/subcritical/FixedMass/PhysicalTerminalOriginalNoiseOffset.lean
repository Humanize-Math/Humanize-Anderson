import FixedMass.PhysicalFiniteModeCovariance
import FixedMass.QuadraticTightnessNoiseHeat

/-! Replacement of a mollified noise offset by the exact original
white-noise offset in the same characteristic function. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalOriginalNoiseOffset_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem measurable_mollified_actual_noise_test
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    (ε : ℝ) (f : C(UnitTorus, ℝ)) :
    Measurable (fun ω ↦ ∫ x, f x * (φ.sample W ε ω x).re) := by
  have h : Measurable (fun p : UnitTorus × Ω ↦ (φ.sample W ε p.2 p.1).re) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ Complex.continuous_re.comp (φ.sample W ε ω).continuous)
      (fun x ↦ Complex.continuous_re.measurable.comp
        ((ContinuousMap.evalCLM ℂ x).continuous.measurable.comp (φ.measurable_sample W ε)))
  exact ((f.continuous.measurable.comp measurable_fst).mul h).stronglyMeasurable.integral_prod_left'.measurable

private theorem integral_whiteNoise_abs_le (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (u : RealTorusL2) :
    (∫ ω, |W.evaluate u ω| ∂P) ≤ Real.sqrt 2 * ‖u‖ := by
  have h := whiteNoise_terminal_eLpNorm_nat_le W u 1
  rw [Nat.cast_one, eLpNorm_one_eq_lintegral_enorm] at h
  simp only [Nat.cast_one,mul_one] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
    (W.measurable_evaluate u).abs.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  simp_rw [← Real.norm_eq_abs,ofReal_norm_eq_enorm]
  exact h

theorem norm_testedCharacteristic_mollified_offset_sub_whiteNoise_le
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (f : C(UnitTorus, ℝ)) {K : ℝ≥0} (hLip : LipschitzWith K f)
    (Y : Ω → ℝ) (hY : Measurable Y) (t : ℝ) :
    ‖testedCharacteristic P (fun ω ↦ Y ω + ∫ x, f x * (φ.sample W ε ω x).re) t -
      testedCharacteristic P (fun ω ↦ Y ω + W.evaluate
        (ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f) ω) t‖ ≤
      |t| * (Real.sqrt 2 * ((K : ℝ) * (ε * φ.radius))) := by
  let a := ∫ x, f x • φ.test hε x
  let v := ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f
  let F (ω : Ω) := ∫ x, f x * (φ.sample W ε ω x).re
  let A (ω : Ω) := Y ω + F ω
  let B (ω : Ω) := Y ω + W.evaluate v ω
  have hA : Measurable A := hY.add (measurable_mollified_actual_noise_test W φ ε f)
  have hB : Measurable B := hY.add (W.measurable_evaluate v)
  have hLin := W.linearIsometry_coeFn (a-v)
  rw [map_sub] at hLin
  have hEq : (fun ω ↦ A ω-B ω) =ᵐ[P] W.evaluate (a-v) := by
    filter_upwards [ae_integral_mollified_actual_noise_test W φ hε f,hLin,
      W.linearIsometry_coeFn a,W.linearIsometry_coeFn v,Lp.coeFn_sub (W.linearIsometry a)
        (W.linearIsometry v)] with ω hF hL hA' hB' hSub
    change F ω = W.evaluate a ω at hF
    rw [← hL,hSub,Pi.sub_apply,hA',hB']
    change Y ω+F ω-(Y ω+W.evaluate v ω) = _
    rw [hF]
    ring
  have hIP := (whiteNoise_terminal_memLp_two W (a-v)).integrable (by norm_num)
  have hI : Integrable (fun ω ↦ A ω-B ω) P := hIP.congr hEq.symm
  refine (norm_testedCharacteristic_sub_le hA hB hI t).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  rw [integral_congr_ae (hEq.mono fun _ h ↦ congrArg abs h)]
  exact (integral_whiteNoise_abs_le W (a-v)).trans (mul_le_mul_of_nonneg_left
    (φ.norm_integral_smul_test_sub_le hε f hLip) (Real.sqrt_nonneg _))

theorem tendsto_testedCharacteristic_mollified_offset_sub_whiteNoise
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    (f : C(UnitTorus, ℝ)) {K : ℝ≥0} (hLip : LipschitzWith K f)
    (Y : ℝ → Ω → ℝ) (hY : ∀ ε, Measurable (Y ε)) (t : ℝ) :
    Tendsto (fun ε ↦
      testedCharacteristic P (fun ω ↦ Y ε ω + ∫ x, f x * (φ.sample W ε ω x).re) t -
      testedCharacteristic P (fun ω ↦ Y ε ω + W.evaluate
        (ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f) ω) t) cutoffFilter (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hε : Tendsto (fun x : ℝ ↦ x) cutoffFilter (𝓝 0) := nhdsWithin_le_nhds
  have hRate := (((hε.mul_const φ.radius).const_mul (K : ℝ)).const_mul (Real.sqrt 2)).const_mul |t|
  simp only [zero_mul,mul_zero] at hRate
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hRate
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact norm_testedCharacteristic_mollified_offset_sub_whiteNoise_le W φ hε f hLip (Y ε) (hY ε) t

end FixedMass
