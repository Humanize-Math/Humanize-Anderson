import FixedMass.CumulantIndependentSplit

/-! Quantitative replacement of bounded random slots on a small event. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

theorem eLpNorm_le_of_small_exception {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {X : Ω → ℂ} {b d p : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hProb : P E ≤ ENNReal.ofReal p) {k : ℕ} (hk : 0 < k)
    (hGlobal : ∀ᵐ ω ∂P, ‖X ω‖ ≤ b) (hLocal : ∀ᵐ ω ∂P, ω ∉ E → ‖X ω‖ ≤ d) :
    eLpNorm X k P ≤ ENNReal.ofReal (d + b * p ^ (1 / (k : ℝ))) := by
  let Z := E.indicator (fun _ : Ω ↦ b)
  have hZ : Measurable Z := measurable_const.indicator hE
  have hAE : ∀ᵐ ω ∂P, ‖X ω‖ ≤ ((fun _ : Ω ↦ d) + Z) ω := by
    filter_upwards [hGlobal,hLocal] with ω hω hω'
    by_cases h : ω ∈ E
    · simpa only [Pi.add_apply,Z,indicator_of_mem h] using hω.trans (le_add_of_nonneg_left hd)
    · simpa only [Pi.add_apply,Z,indicator_of_not_mem h,add_zero] using hω' h
  have hk₁ : 1 ≤ (k : ℝ≥0∞) := by exact_mod_cast hk
  have hk₀ : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hP : P ≠ 0 := by
    intro h
    have h' := congrArg (fun μ : Measure Ω ↦ μ Set.univ) h
    simp at h'
  calc
    _ ≤ eLpNorm ((fun _ : Ω ↦ d) + Z) k P := eLpNorm_mono_ae_real hAE
    _ ≤ eLpNorm (fun _ : Ω ↦ d) k P + eLpNorm Z k P :=
      eLpNorm_add_le aestronglyMeasurable_const hZ.aestronglyMeasurable hk₁
    _ ≤ ENNReal.ofReal (d + b * p ^ (1 / (k : ℝ))) := by
      rw [eLpNorm_const _ hk₀ hP,eLpNorm_indicator_const hE hk₀ (ENNReal.natCast_ne_top _),measure_univ,
        ENNReal.one_rpow,mul_one,ENNReal.toReal_natCast,← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm,
        Real.norm_of_nonneg hb,Real.norm_of_nonneg hd,ENNReal.ofReal_add hd (by positivity),
        ENNReal.ofReal_mul hb,← ENNReal.ofReal_rpow_of_nonneg hp (by positivity)]
      exact add_le_add_left (mul_le_mul_left' (ENNReal.rpow_le_rpow hProb (by positivity)) _) _

set_option maxHeartbeats 850000 in
theorem norm_uvOrderedCumulant_sub_le_of_small_exceptions
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    (X Y : I → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hCard : 0 < Fintype.card I) {D d p : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (hp : 0 ≤ p)
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (hProb : ∀ i, P (E i) ≤ ENNReal.ofReal p)
    (hXBound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D) (hYBound : ∀ i, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ D)
    (hXY : ∀ i, ∀ᵐ ω ∂P, ω ∉ E i → ‖X i ω - Y i ω‖ ≤ d) :
    ‖uvOrderedCumulant P X - uvOrderedCumulant P Y‖ ≤
      ((2 : ℝ) ^ Fintype.card I * cumulantWeightSum I * (2*D) ^ (Fintype.card I - 1)) *
        (d + (2*D) * p ^ (1 / (Fintype.card I : ℝ))) := by
  classical
  let b := d + (2*D) * p ^ (1 / (Fintype.card I : ℝ))
  let ε := min b (2*D)
  have h₂ : 0 ≤ 2*D := by positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hε : 0 ≤ ε := le_min hb h₂
  have hY₀ (i : I) : eLpNorm (Y i) (Fintype.card I) P ≤ ENNReal.ofReal (2*D) := by
    have h := (hYBound i).mono fun _ h ↦ h.trans (by linarith only [hD] : D ≤ 2*D)
    simpa only [measure_univ,ENNReal.one_rpow,one_mul] using
      (eLpNorm_le_of_ae_bound (p := (Fintype.card I : ℝ≥0∞)) h)
  have hError (i : I) : eLpNorm (X i - Y i) (Fintype.card I) P ≤ ENNReal.ofReal ε := by
    have hGlob : ∀ᵐ ω ∂P, ‖(X i-Y i) ω‖ ≤ 2*D := by
      filter_upwards [hXBound i,hYBound i] with ω h₁ h₂
      exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
    have h := eLpNorm_le_of_small_exception (hE i) h₂ hd hp (hProb i) hCard hGlob (hXY i)
    by_cases hmin : b ≤ 2*D
    · simpa only [ε,min_eq_left hmin,b] using h
    · simpa only [ε,min_eq_right (le_of_not_ge hmin),measure_univ,ENNReal.one_rpow,one_mul] using
        (eLpNorm_le_of_ae_bound (p := (Fintype.card I : ℝ≥0∞)) hGlob)
  have h := norm_uvOrderedCumulant_sub_le_of_slotLpError X Y hX hY hε (min_le_right _ _) hY₀ hError
  rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at h
  refine h.trans ?_
  have hB := mul_le_mul_of_nonneg_left (min_le_left b (2*D))
    (show 0 ≤ (2 : ℝ) ^ Fintype.card I * cumulantWeightSum I * (2*D) ^ (Fintype.card I - 1)
      from mul_nonneg (mul_nonneg (by positivity) (cumulantWeightSum_nonneg I)) (pow_nonneg h₂ _))
  dsimp only [ε]
  convert hB using 1 <;> ring

end FixedMass
