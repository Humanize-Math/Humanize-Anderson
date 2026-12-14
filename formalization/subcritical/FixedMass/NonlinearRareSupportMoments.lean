import FixedMass.FactorialMomentMGF

/-! From the actual local activation probability to the small
nonlinear jump moment scale of v9, §5.2. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

theorem exp_neg_mul_le_nat_ratio_pow {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 0 < p) :
    Real.exp (-a) ≤ ((p : ℝ)/a)^p := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp
  have hArg : -a = (p : ℝ)*(-(a/p)) := by field_simp [hp₀.ne']; ring
  rw [hArg,Real.exp_nat_mul]
  refine pow_le_pow_left₀ (Real.exp_nonneg _) ?_ p
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) ha,one_mul]
  have h1 := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) : a/(p:ℝ) ≤ a/p+1).trans
    (Real.add_one_le_exp (a/p))
  simpa only [div_le_iff₀ hp₀,mul_comm (Real.exp (a / (p : ℝ)))] using h1

set_option maxHeartbeats 850000 in
theorem integral_abs_pow_le_of_rare_support
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} (hF : Measurable F) (E : Set Ω) (hE : MeasurableSet E)
    {B C c L : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hL : 0 < L)
    (hBound : ∀ᵐ p ∂P, |F p| ≤ E.indicator (fun _ ↦ B) p)
    (hRare : P.real E ≤ C*Real.exp (-(c*L))) {n : ℕ} (hn : 0 < n) :
    Integrable (fun p ↦ |F p|^n) P ∧
      (∫ p, |F p|^n ∂P) ≤ (B*(max 1 C)*(n : ℝ)/(c*L))^n := by
  have hDom (p : Ω) : 0 ≤ E.indicator (fun _ ↦ B^n) p := indicator_nonneg (fun _ _ ↦ pow_nonneg hB _) _
  have hDomI : Integrable (E.indicator (fun _ ↦ B^n)) P := (integrable_const _).indicator hE
  have hD : ∀ᵐ p ∂P, |F p|^n ≤ E.indicator (fun _ ↦ B^n) p := by
    filter_upwards [hBound] with p hp
    by_cases h : p ∈ E
    · rw [indicator_of_mem h] at hp ⊢
      exact pow_le_pow_left₀ (abs_nonneg _) hp _
    · rw [indicator_of_not_mem h] at hp ⊢
      exact (pow_le_pow_left₀ (abs_nonneg _) hp _).trans_eq (zero_pow hn.ne')
  have hI : Integrable (fun p ↦ |F p|^n) P := hDomI.mono' (hF.abs.pow_const n).aestronglyMeasurable
    (hD.mono fun p hp ↦ by rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)])
  refine ⟨hI,(integral_mono_ae hI hDomI hD).trans ?_⟩
  rw [integral_indicator hE,setIntegral_const,smul_eq_mul]
  have hMax : C ≤ (max 1 C)^n := (le_max_right _ _).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ (le_max_left (1:ℝ) C) (Nat.succ_le_of_lt hn))
  calc
    _ ≤ (C*Real.exp (-(c*L)))*B^n := mul_le_mul_of_nonneg_right hRare (pow_nonneg hB _)
    _ ≤ ((max 1 C)^n*((n : ℝ)/(c*L))^n)*B^n := mul_le_mul_of_nonneg_right
      (mul_le_mul hMax (exp_neg_mul_le_nat_ratio_pow (mul_pos hc hL) hn) (Real.exp_nonneg _) (by positivity))
      (pow_nonneg hB _)
    _ = _ := by rw [← mul_pow,← mul_pow]; congr 1; ring

theorem integral_norm_pow_le_of_rare_support_set
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → E}
    (hF : Measurable (fun ω ↦ ‖F ω‖)) (S : Set Ω)
    {B C c L : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hL : 0 < L)
    (hBound : ∀ᵐ ω ∂P, ‖F ω‖ ≤ S.indicator (fun _ ↦ B) ω)
    (hRare : P.real S ≤ C*Real.exp (-(c*L))) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω ↦ ‖F ω‖^n) P ∧
      (∫ ω, ‖F ω‖^n ∂P) ≤ (B*(max 1 C)*(n : ℝ)/(c*L))^n := by
  let T := toMeasurable P S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hST : S ⊆ T := subset_toMeasurable _ _
  have hRare' : P.real T ≤ C*Real.exp (-(c*L)) := by
    simpa only [Measure.real_def,T,measure_toMeasurable] using hRare
  have hB' : ∀ᵐ ω ∂P, |‖F ω‖| ≤ T.indicator (fun _ ↦ B) ω :=
    hBound.mono fun ω hω ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact hω.trans (indicator_le_indicator_of_subset hST (fun _ ↦ hB) _)
  simpa only [abs_of_nonneg (norm_nonneg _)] using
    integral_abs_pow_le_of_rare_support hF T hT hB hc hL hB' hRare' hn

theorem integral_norm_pow_le_exp_of_rare_support_set
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → E}
    (hF : Measurable (fun ω ↦ ‖F ω‖)) (S : Set Ω)
    {B C c L : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ᵐ ω ∂P, ‖F ω‖ ≤ S.indicator (fun _ ↦ B) ω)
    (hRare : P.real S ≤ C*Real.exp (-(c*L))) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω ↦ ‖F ω‖^n) P ∧
      (∫ ω, ‖F ω‖^n ∂P) ≤ (B*(max 1 C)*Real.exp (-(c*L/(n:ℝ))))^n := by
  let T := toMeasurable P S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hDomI : Integrable (T.indicator (fun _ : Ω ↦ B^n)) P := (integrable_const _).indicator hT
  have hD : ∀ᵐ p ∂P, ‖F p‖^n ≤ T.indicator (fun _ ↦ B^n) p := by
    filter_upwards [hBound] with p hp
    have h := hp.trans (indicator_le_indicator_of_subset (subset_toMeasurable P S) (fun _ ↦ hB) p)
    change ‖F p‖ ≤ T.indicator (fun _ ↦ B) p at h
    by_cases hMem : p ∈ T
    · rw [indicator_of_mem hMem] at h ⊢
      exact pow_le_pow_left₀ (norm_nonneg _) h _
    · rw [indicator_of_not_mem hMem] at h ⊢
      exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans_eq (zero_pow hn.ne')
  have hI : Integrable (fun p ↦ ‖F p‖^n) P := hDomI.mono' (hF.pow_const n).aestronglyMeasurable
    (hD.mono fun p hp ↦ by rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)])
  have hRare' : P.real T ≤ C*Real.exp (-(c*L)) := by
    simpa only [Measure.real_def,T,measure_toMeasurable] using hRare
  have hMax : C ≤ (max 1 C)^n := (le_max_right _ _).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ (le_max_left (1:ℝ) C) (Nat.succ_le_of_lt hn))
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hExp : (Real.exp (-(c*L/(n:ℝ))))^n = Real.exp (-(c*L)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hn₀.ne'] <;> ring
  refine ⟨hI,(integral_mono_ae hI hDomI hD).trans ?_⟩
  rw [integral_indicator hT,setIntegral_const,smul_eq_mul]
  calc
    _ ≤ (C*Real.exp (-(c*L)))*B^n := mul_le_mul_of_nonneg_right hRare' (pow_nonneg hB _)
    _ ≤ ((max 1 C)^n*Real.exp (-(c*L)))*B^n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMax (Real.exp_nonneg _)) (pow_nonneg hB _)
    _ = _ := by rw [mul_pow,mul_pow,hExp]; ring

end FixedMass
