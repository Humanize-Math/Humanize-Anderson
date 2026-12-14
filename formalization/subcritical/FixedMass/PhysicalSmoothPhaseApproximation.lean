import FixedMass.PhysicalTerminalOriginalNoiseOffset

/-! Weighted Fourier truncation of characteristic functions. The
finite supports may grow with the physical cutoff. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

variable {Ω ι J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1300000 in
theorem tendsto_testedCharacteristic_growing_cutoff_of_summable_mode_envelope
    {l : Filter ι} (T : ι → Finset J) (Y : ι → J → Ω → ℝ)
    (c M : J → ℝ) (t : ℝ)
    (hY : ∀ i j, Measurable (Y i j))
    (hI : ∀ i j, Integrable (Y i j) P)
    (hM : ∀ j, 0 ≤ M j) (hSum : Summable (fun j ↦ |c j| * M j))
    (hBound : ∀ᶠ i in l, ∀ j ∈ T i, (∫ p, |Y i j p| ∂P) ≤ M j)
    (hCover : ∀ s : Finset J, ∀ᶠ i in l, s ⊆ T i)
    (C : Finset J → ℂ) (limit : ℂ)
    (hC : ∀ s, Tendsto (fun i ↦
      testedCharacteristic P (fun p ↦ ∑ j ∈ s, c j * Y i j p) t) l (𝓝 (C s)))
    (hLimit : Tendsto C atTop (𝓝 limit)) :
    Tendsto (fun i ↦ testedCharacteristic P (fun p ↦ ∑ j ∈ T i, c j * Y i j p) t) l (𝓝 limit) := by
  classical
  let d (j : J) := |c j| * M j
  have hd (j : J) : 0 ≤ d j := mul_nonneg (abs_nonneg _) (hM j)
  let U (i : ι) (s : Finset J) (p : Ω) := ∑ j ∈ s, c j * Y i j p
  let Φ (i : ι) (s : Finset J) := testedCharacteristic P (U i s) t
  have hΦ (i : ι) (s : Finset J) (hs : s ⊆ T i)
      (hi : ∀ j ∈ T i, (∫ p, |Y i j p| ∂P) ≤ M j) :
      ‖Φ i (T i) - Φ i s‖ ≤ |t| * ((∑' j, d j) - ∑ j ∈ s, d j) := by
    have hMeas (u : Finset J) : Measurable (U i u) := Finset.measurable_sum _ fun j _ ↦ (hY i j).const_mul _
    have hInt (u : Finset J) : Integrable (U i u) P :=
      integrable_finset_sum _ fun j _ ↦ (hI i j).const_mul _
    have hSub (p : Ω) : U i (T i) p - U i s p = U i (T i \ s) p := by
      dsimp only [U]
      rw [← Finset.sum_sdiff hs]
      exact add_sub_cancel_right _ _
    have hDom : Integrable (fun p ↦ ∑ j ∈ T i \ s, |c j| * |Y i j p|) P :=
      integrable_finset_sum _ fun j _ ↦ (hI i j).abs.const_mul _
    have hP (p : Ω) : |U i (T i) p - U i s p| ≤ ∑ j ∈ T i \ s, |c j| * |Y i j p| := by
      rw [hSub]
      simp_rw [← abs_mul]
      exact Finset.abs_sum_le_sum_abs _ _
    refine (norm_testedCharacteristic_sub_le (hMeas _) (hMeas _) ((hInt _).sub (hInt _)) t).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    refine (integral_mono ((hInt _).sub (hInt _)).abs hDom hP).trans ?_
    rw [integral_finset_sum _ (fun j _ ↦ (hI i j).abs.const_mul _)]
    simp_rw [integral_const_mul]
    have hTs : ∑ j ∈ T i, d j ≤ ∑' j, d j := hSum.sum_le_tsum (T i) (fun j _ ↦ hd j)
    rw [← Finset.sum_sdiff hs] at hTs
    refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (hi j (Finset.mem_sdiff.mp hj).1) (abs_nonneg _)).trans ?_
    exact le_sub_iff_add_le.mpr hTs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hTail : Tendsto (fun s : Finset J ↦ |t| * ((∑' j, d j) - ∑ j ∈ s, d j)) atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : Finset J ↦ ∑' j, d j) atTop (𝓝 (∑' j, d j)) :=
      tendsto_const_nhds
    have hs : HasSum d (∑' j, d j) := hSum.hasSum
    have h := (hConst.sub hs).const_mul |t|
    simpa only [sub_self,mul_zero] using h
  have hSmallTail := hTail.eventually_lt_const (show 0 < ε/3 by positivity)
  have hSmallC := (Metric.tendsto_nhds.mp hLimit) (ε/3) (by positivity)
  obtain ⟨s,hs⟩ := (hSmallTail.and hSmallC).exists
  have hΦLim := (Metric.tendsto_nhds.mp (hC s)) (ε/3) (by positivity)
  filter_upwards [hCover s,hBound,hΦLim] with i hci hbi hφi
  have hB := ((hΦ i s hci hbi).trans_lt hs.1)
  have h₁ : dist (Φ i (T i)) (Φ i s) < ε/3 := by simpa only [dist_eq_norm] using hB
  have h₂ : dist (Φ i s) (C s) < ε/3 := hφi
  have h₃ : dist (C s) limit < ε/3 := hs.2
  change dist (Φ i (T i)) limit < ε
  exact (dist_triangle _ (Φ i s) _).trans_lt
    ((add_lt_add h₁ ((dist_triangle _ (C s) _).trans_lt (add_lt_add h₂ h₃))).trans_le (by linarith))

theorem tendsto_testedCharacteristic_complex_growing_cutoff_of_envelope
    {l : Filter ι} (T : ι → Finset J) (Y : ι → J → Ω → ℂ)
    (c : J → ℂ) (M : J → ℝ) (t : ℝ)
    (hY : ∀ i j, Measurable (Y i j))
    (hI : ∀ᶠ i in l, ∀ j ∈ T i, Integrable (Y i j) P)
    (hM : ∀ j, 0 ≤ M j) (hSum : Summable (fun j ↦ ‖c j‖ * M j))
    (hBound : ∀ᶠ i in l, ∀ j ∈ T i, (∫ p, ‖Y i j p‖ ∂P) ≤ M j)
    (hCover : ∀ s : Finset J, ∀ᶠ i in l, s ⊆ T i)
    (C : Finset J → ℂ) (limit : ℂ)
    (hC : ∀ s, Tendsto (fun i ↦
      testedCharacteristic P (fun p ↦ (∑ j ∈ s, c j * Y i j p).re) t) l (𝓝 (C s)))
    (hLimit : Tendsto C atTop (𝓝 limit)) :
    Tendsto (fun i ↦ testedCharacteristic P (fun p ↦ (∑ j ∈ T i, c j * Y i j p).re) t) l (𝓝 limit) := by
  classical
  let Z (i : ι) (j : J) (p : Ω) : ℝ :=
    if Integrable (Y i j) P then ((↑(‖c j‖) : ℂ)⁻¹ * (c j * Y i j p)).re else 0
  have hZ (i : ι) (j : J) : Measurable (Z i j) := by
    unfold Z
    split
    · exact Complex.continuous_re.measurable.comp (measurable_const.mul (measurable_const.mul (hY i j)))
    · exact measurable_const
  have hZI (i : ι) (j : J) : Integrable (Z i j) P := by
    unfold Z
    split
    · rename_i h
      exact ((h.const_mul (c j)).const_mul ((↑(‖c j‖) : ℂ)⁻¹)).re
    · exact integrable_const _
  have hZeq (i : ι) (j : J) (hi : Integrable (Y i j) P) (p : Ω) :
      ‖c j‖ * Z i j p = (c j * Y i j p).re := by
    unfold Z
    rw [if_pos hi]
    by_cases hj : c j = 0
    · simp [hj]
    · rw [← Complex.re_ofReal_mul,← mul_assoc, mul_inv_cancel₀ (by
        exact_mod_cast norm_ne_zero_iff.mpr hj : (↑‖c j‖ : ℂ) ≠ 0),one_mul]
  have hZInequality (i : ι) (j : J) (p : Ω) : |Z i j p| ≤ ‖Y i j p‖ := by
    unfold Z
    split
    · by_cases hj : c j = 0
      · simp [hj]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
        ← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hj),one_mul]
    · simpa only [abs_zero] using norm_nonneg (Y i j p)
  have hB : ∀ᶠ i in l, ∀ j ∈ T i, (∫ p, |Z i j p| ∂P) ≤ M j := by
    filter_upwards [hI,hBound] with i hi hb
    intro j hj
    exact (integral_mono (hZI i j).abs (hi j hj).norm (hZInequality i j)).trans (hb j hj)
  have hZone (i : ι) (s : Finset J) (hi : ∀ j ∈ s, Integrable (Y i j) P) :
      (fun p ↦ ∑ j ∈ s, ‖c j‖ * Z i j p) = fun p ↦ (∑ j ∈ s, c j * Y i j p).re := by
    funext p
    change (∑ j ∈ s, ‖c j‖ * Z i j p) = Complex.reCLM (∑ j ∈ s, c j * Y i j p)
    rw [map_sum (Complex.reCLM : ℂ →L[ℝ] ℝ)]
    exact Finset.sum_congr rfl fun j hj ↦ hZeq i j (hi j hj) p
  have hCZ (s : Finset J) : Tendsto (fun i ↦
      testedCharacteristic P (fun p ↦ ∑ j ∈ s, ‖c j‖ * Z i j p) t) l (𝓝 (C s)) := by
    refine (hC s).congr' ?_
    filter_upwards [hI,hCover s] with i hi hs
    rw [hZone i s (fun j hj ↦ hi j (hs hj))]
  have h := tendsto_testedCharacteristic_growing_cutoff_of_summable_mode_envelope T Z
    (fun j ↦ ‖c j‖) M t hZ hZI hM
    (by simpa only [abs_of_nonneg (norm_nonneg _)] using hSum) hB hCover C limit hCZ hLimit
  refine h.congr' ?_
  filter_upwards [hI] with i hi
  rw [hZone i (T i) hi]

end FixedMass
