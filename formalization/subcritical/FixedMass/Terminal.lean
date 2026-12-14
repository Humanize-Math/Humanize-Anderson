import PAM4D.Gaussian

namespace FixedMass

open Filter MeasureTheory PAM4D Set
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- A phase test costs its Lipschitz error on the good event and at most twice
the probability of the complement. The real observations need only be measurable. -/
theorem norm_testedCharacteristic_sub_le_of_good_event {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {S : Set Ω} (hS : MeasurableSet S) {b : ℝ} (hb : 0 ≤ b)
    (hClose : ∀ ω ∈ S, |X ω - Y ω| ≤ b) :
    ‖testedCharacteristic P X 1 - testedCharacteristic P Y 1‖ ≤ b + 2 * (P Sᶜ).toReal := by
  let phase (U : Ω → ℝ) (ω : Ω) : ℂ := Complex.exp ((U ω : ℂ) * Complex.I)
  have hNorm (U : Ω → ℝ) (ω : Ω) : ‖phase U ω‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I (U ω)
  have hPhase (U : Ω → ℝ) (hU : Measurable U) : Integrable (phase U) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω => (hNorm U ω).le)
    exact (unit_phase_lipschitz.continuous.measurable.comp hU).aestronglyMeasurable
  let difference (ω : Ω) := phase X ω - phase Y ω
  have hInt : Integrable difference P := (hPhase X hX).sub (hPhase Y hY)
  have hBound (ω : Ω) : ‖difference ω‖ ≤ 2 := by
    simpa only [difference, hNorm, one_add_one_eq_two] using norm_sub_le (phase X ω) (phase Y ω)
  have hGood (ω : Ω) (hω : ω ∈ S) : ‖difference ω‖ ≤ b := by
    have hLip := unit_phase_lipschitz.dist_le_mul (X ω) (Y ω)
    have hPoint : ‖difference ω‖ ≤ |X ω - Y ω| := by
      simpa only [difference, phase, dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs] using hLip
    exact hPoint.trans (hClose ω hω)
  have hMass : (P S).toReal ≤ 1 := by
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by simpa using (measure_mono (μ := P) (subset_univ S)))
  simp only [testedCharacteristic, one_mul]
  change ‖(∫ ω, phase X ω ∂P) - ∫ ω, phase Y ω ∂P‖ ≤ _
  rw [← integral_sub (hPhase X hX) (hPhase Y hY)]
  let I := ∫ ω, difference ω ∂P
  let J := ∫ ω in S, difference ω ∂P
  change ‖I‖ ≤ _
  calc
    ‖I‖ ≤ ‖J‖ + ‖I - J‖ := by
      have h := norm_add_le (I - J) J
      rw [sub_add_cancel] at h
      simpa only [add_comm] using h
    _ ≤ b + 2 * (P Sᶜ).toReal := by
      apply add_le_add
      · exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hGood).trans
          (mul_le_of_le_one_right hb hMass)
      · simpa only [I, J, Measure.real_def, mul_comm] using
          norm_integral_sub_setIntegral_le (Eventually.of_forall hBound) hS hInt

/-- A common centering and noise phase cancel in the good-event comparison
of two scalar resolvent pairings after division by the coupling. -/
theorem norm_normalized_testedCharacteristic_sub_le_of_good_event {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {S : Set Ω} (hS : MeasurableSet S) {g b : ℝ} (hg : g ≠ 0) (hb : 0 ≤ b)
    (center : ℝ) (hClose : ∀ ω ∈ S, |X ω - Y ω| ≤ |g| * b) :
    ‖testedCharacteristic P (fun ω => (X ω - center) / g + Z ω) 1 -
      testedCharacteristic P (fun ω => (Y ω - center) / g + Z ω) 1‖ ≤
        b + 2 * (P Sᶜ).toReal := by
  apply norm_testedCharacteristic_sub_le_of_good_event
    (((hX.sub measurable_const).div_const g).add hZ)
    (((hY.sub measurable_const).div_const g).add hZ) hS hb
  intro ω hω
  rw [add_sub_add_right_eq_sub, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    div_le_iff₀ (abs_pos.mpr hg), mul_comm]
  exact hClose ω hω

/-- Comparison at a vanishing good-event error and vanishing bad-event
probability, along the same cutoff filter as the resolvent limit. -/
theorem tendsto_testedCharacteristic_sub_zero_of_good_events {P : Measure Ω}
    [IsProbabilityMeasure P] {l : Filter ι} {X Y : ι → Ω → ℝ} {S : ι → Set Ω} {b : ι → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hS : ∀ i, MeasurableSet (S i))
    (hClose : ∀ᶠ i in l, 0 ≤ b i ∧ ∀ ω ∈ S i, |X i ω - Y i ω| ≤ b i)
    (hSmall : Tendsto b l (𝓝 0))
    (hBad : Tendsto (fun i => (P (S i)ᶜ).toReal) l (𝓝 0)) :
    Tendsto (fun i => testedCharacteristic P (X i) 1 - testedCharacteristic P (Y i) 1) l
      (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hErr : Tendsto (fun i => b i + 2 * (P (S i)ᶜ).toReal) l (𝓝 0) := by
    simpa using hSmall.add (hBad.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hErr
  filter_upwards [hClose] with i hi
  exact norm_testedCharacteristic_sub_le_of_good_event (hX i) (hY i) (hS i) hi.1 hi.2

end FixedMass
