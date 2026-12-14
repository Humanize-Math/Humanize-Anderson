import FixedMass.PoissonScoreBudget

/-! Apply the exceptional-score estimate after the real conditional
envelopes have been averaged under the original experiment. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem averaged_rare_reference_envelope_le_of_score_cutoff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Rare Clip Exceptional : Set Ω}
    (hRare : MeasurableSet Rare) (hClip : MeasurableSet Clip) (hEx : MeasurableSet Exceptional)
    {A C : Ω → ℝ} (hA : Measurable A) (hC : MemLp C 2 μ)
    {a L J K M E : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hA₀ : ∀ p, 0 ≤ A p) (hA₁ : ∀ p, A p ≤ M) (hC₀ : ∀ p, 0 ≤ C p)
    (hCut : ∀ p ∉ Exceptional, C p ≤ K) :
    J*(∫ p, Rare.indicator A p ∂μ)+2*μ.real Clip+
        a*(2*∫ p, Rare.indicator C p ∂μ) +
        10*L*J*(∫ p, Rare.indicator (fun p ↦ C p*A p) p ∂μ) +
        2*(∫ p, Clip.indicator (Rare.indicator C) p ∂μ)+E ≤
      (1+10*L*K)*J*(∫ p, Rare.indicator A p ∂μ)+(2+2*K)*μ.real Clip+
        a*(2*K)+(2*a+10*L*J*M+2)*
          (Real.sqrt (μ.real Exceptional)*Real.sqrt (∫ p, C p^2 ∂μ))+E := by
  let S := Real.sqrt (μ.real Exceptional)*Real.sqrt (∫ p, C p^2 ∂μ)
  let I := Rare.indicator (fun _ : Ω ↦ (1 : ℝ))
  let V := Rare.indicator A
  let B := Rare∩Clip
  let W := B.indicator (fun _ : Ω ↦ (1 : ℝ))
  have hB : MeasurableSet B := hRare.inter hClip
  have hIM : Measurable I := measurable_const.indicator hRare
  have hWM : Measurable W := measurable_const.indicator hB
  have hVM : Measurable V := hA.indicator hRare
  have indicator_one_bounds (D : Set Ω) (p : Ω) :
      0 ≤ D.indicator (fun _ : Ω ↦ (1 : ℝ)) p ∧ D.indicator (fun _ : Ω ↦ (1 : ℝ)) p ≤ 1 := by
    by_cases h : p ∈ D <;> simp [h]
  have hV₀ (p : Ω) : 0 ≤ V p := indicator_nonneg (fun _ _ ↦ hA₀ _) p
  have hV₁ (p : Ω) : V p ≤ M := by
    by_cases h : p ∈ Rare
    · exact (indicator_of_mem h A).trans_le (hA₁ p)
    · exact (indicator_of_not_mem h A).trans_le hM
  have hEqI (p : Ω) : I p*C p = Rare.indicator C p := by
    by_cases h : p ∈ Rare <;> simp [I,h]
  have hEqV (p : Ω) : V p*C p = Rare.indicator (fun p ↦ C p*A p) p := by
    by_cases h : p ∈ Rare <;> simp [V,h,mul_comm]
  have hEqW (p : Ω) : W p*C p = Clip.indicator (Rare.indicator C) p := by
    by_cases h : p ∈ Rare <;> by_cases h' : p ∈ Clip <;> simp [W,B,h,h']
  have hMeanI : (∫ p, I p ∂μ) ≤ 1 := by
    rw [show (∫ p, I p ∂μ) = μ.real Rare from integral_indicator_one hRare]
    simpa only [Measure.real_def,ENNReal.toReal_one] using
      ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (prob_le_one : μ Rare ≤ 1)
  have hMeanW : (∫ p, W p ∂μ) ≤ μ.real Clip := by
    rw [show (∫ p, W p ∂μ) = μ.real B from integral_indicator_one hB]
    exact measureReal_mono inter_subset_right
  have hScoreI := integral_bounded_observable_score_le hEx hIM hC zero_le_one hK
    (fun p ↦ (indicator_one_bounds Rare p).1) (fun p ↦ (indicator_one_bounds Rare p).2) hC₀ hCut
  have hScoreV := integral_bounded_observable_score_le hEx hVM hC hM hK hV₀ hV₁ hC₀ hCut
  have hScoreW := integral_bounded_observable_score_le hEx hWM hC zero_le_one hK
    (fun p ↦ (indicator_one_bounds B p).1) (fun p ↦ (indicator_one_bounds B p).2) hC₀ hCut
  have hI : (∫ p, Rare.indicator C p ∂μ) ≤ K+S := by
    have h : (∫ p, Rare.indicator C p ∂μ) ≤ K*(∫ p, I p ∂μ)+S := by
      simpa only [hEqI,one_mul,S] using hScoreI
    exact h.trans (by simpa only [mul_one] using
      add_le_add_right (mul_le_mul_of_nonneg_left hMeanI hK) S)
  have hV : (∫ p, Rare.indicator (fun p ↦ C p*A p) p ∂μ) ≤ K*(∫ p, Rare.indicator A p ∂μ)+M*S := by
    simpa only [hEqV,V,S] using hScoreV
  have hW : (∫ p, Clip.indicator (Rare.indicator C) p ∂μ) ≤ K*μ.real Clip+S := by
    have h : (∫ p, Clip.indicator (Rare.indicator C) p ∂μ) ≤ K*(∫ p, W p ∂μ)+S := by
      simpa only [hEqW,one_mul,S] using hScoreW
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hMeanW hK) S)
  calc
    _ ≤ J*(∫ p, Rare.indicator A p ∂μ)+2*μ.real Clip+a*(2*(K+S)) +
        10*L*J*(K*(∫ p, Rare.indicator A p ∂μ)+M*S)+2*(K*μ.real Clip+S)+E := by
      gcongr
    _ = _ := by dsimp only [S]; ring

end FixedMass
