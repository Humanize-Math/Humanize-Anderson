import FixedMass.NonlinearWeightedSpatialMoments

/-! Spatial averaging for unbounded initial truncation errors. The
deterministic mass factor is the same as for the bounded flow cells. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem integrable_prod_abs_pow_of_uniform_moments
    {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (ν : Measure T) [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (F : Ω → T → ℝ) (hF : Measurable (uncurry F)) {B : ℝ} (hB : 0 ≤ B)
    {n : ℕ} (hMom : ∀ x, Integrable (fun ω ↦ |F ω x|^n) P ∧
      (∫ ω, |F ω x|^n ∂P) ≤ B^n) :
    Integrable (fun p : Ω × T ↦ |F p.1 p.2|^n) (P.prod ν) := by
  let H (p : Ω × T) := |F p.1 p.2|^n
  have hH : Measurable H := by simpa only [H,uncurry,Real.norm_eq_abs] using hF.norm.pow_const n
  apply (integrable_prod_iff' hH.aestronglyMeasurable).2
  refine ⟨ae_of_all _ fun x ↦ (hMom x).1,?_⟩
  refine (integrable_const (B^n)).mono'
    (hH.norm.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  have h₀ (ω : Ω) : 0 ≤ H (ω,x) := pow_nonneg (abs_nonneg _) _
  simp_rw [Real.norm_of_nonneg (h₀ _),Real.norm_of_nonneg (integral_nonneg h₀)]
  exact (hMom x).2

set_option maxHeartbeats 1300000 in
theorem integral_abs_nonlinearWeightedSpatialAverage_pow_le_of_uniform_moments
    {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (ν : Measure T) [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    (F : Ω → T → ℝ) (hF : Measurable (uncurry F)) {B : ℝ} (hB : 0 ≤ B)
    {n : ℕ} (hn : 0 < n)
    (hMom : ∀ x, Integrable (fun ω ↦ |F ω x|^n) P ∧
      (∫ ω, |F ω x|^n ∂P) ≤ B^n) :
    Integrable (fun ω ↦ |∫ x, F ω x ∂ν|^n) P ∧
      (∫ ω, |∫ x, F ω x ∂ν|^n ∂P) ≤ (ν.real univ*B)^n := by
  by_cases hν : ν = 0
  · simp [hν,zero_pow hn.ne',Measure.real_def]
  have hM₀ : ν univ ≠ 0 := by
    intro h
    apply hν
    ext s _
    rw [show (0 : Measure T) s = 0 by simp]
    exact le_antisymm ((measure_mono (subset_univ s)).trans_eq h) (zero_le _)
  have hMTop : ν univ ≠ ⊤ := measure_ne_top _ _
  let ρ := (ν univ)⁻¹ • ν
  letI : IsProbabilityMeasure ρ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hM₀ hMTop]⟩
  have hνρ : ν univ • ρ = ν := by
    dsimp only [ρ]
    rw [← smul_assoc,smul_eq_mul,ENNReal.mul_inv_cancel hM₀ hMTop,one_smul]
  let H (p : Ω × T) := |F p.1 p.2|^n
  have hHI : Integrable H (P.prod ρ) :=
    integrable_prod_abs_pow_of_uniform_moments P ρ F hF hB hMom
  have hAI : Integrable (fun p : Ω × T ↦ |F p.1 p.2|) (P.prod ρ) := by
    have hAbs : Measurable (fun p : Ω × T ↦ |F p.1 p.2|) := by
      simpa only [uncurry,Real.norm_eq_abs] using hF.norm
    refine ((integrable_const (1:ℝ)).add hHI).mono' hAbs.aestronglyMeasurable ?_
    refine ae_of_all _ fun p ↦ ?_
    have h₀ := abs_nonneg (F p.1 p.2)
    rw [Real.norm_of_nonneg h₀]
    change |F p.1 p.2| ≤ 1 + |F p.1 p.2|^n
    by_cases h : 1 ≤ |F p.1 p.2|
    · exact (by simpa only [pow_one] using pow_le_pow_right₀ h (show 1 ≤ n from hn) :
        |F p.1 p.2| ≤ |F p.1 p.2|^n).trans (le_add_of_nonneg_left zero_le_one)
    · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (pow_nonneg h₀ _))
  let Z (ω : Ω) := |∫ x, F ω x ∂ρ|^n
  have hZm : Measurable Z := by
    simpa only [Z,uncurry,Real.norm_eq_abs] using
      (hF.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable.norm.pow_const n
  have hPoint : ∀ᵐ ω ∂P, Z ω ≤ ∫ x, H (ω,x) ∂ρ := by
    filter_upwards [hHI.prod_right_ae,hAI.prod_right_ae] with ω hω hω'
    have hj := (convexOn_pow (𝕜 := ℝ) n).map_integral_le (continuous_id.pow n).continuousOn
      isClosed_Ici (ae_of_all _ fun x ↦ abs_nonneg (F ω x)) hω' hω
    exact (pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (F ω) (μ := ρ)) n).trans hj
  have hZI : Integrable Z P := hHI.integral_prod_left.mono' hZm.aestronglyMeasurable
    (hPoint.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)])
  have hZ : (∫ ω, Z ω ∂P) ≤ B^n := by
    refine (integral_mono_ae hZI hHI.integral_prod_left hPoint).trans ?_
    rw [integral_integral_swap hHI]
    calc
      _ ≤ ∫ _ : T, B^n ∂ρ :=
        integral_mono hHI.integral_prod_right (integrable_const _) (fun x ↦ (hMom x).2)
      _ = B^n := by simp
  have hInd : (fun ω ↦ |∫ x, F ω x ∂ν|^n) = fun ω ↦ (ν.real univ)^n*Z ω := by
    funext ω
    have h := integral_smul_measure (μ := ρ) (F ω) (ν univ)
    rw [hνρ] at h
    rw [h,smul_eq_mul,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,mul_pow]
    rfl
  rw [hInd]
  refine ⟨hZI.const_mul _,?_⟩
  rw [integral_const_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left hZ (pow_nonneg measureReal_nonneg _)

end FixedMass
