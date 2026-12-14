import FixedMass.ScreeningClockIntegrable

/-! Real forcings used by the physical projected clock estimates
are integrable for bounded measurable mean and covariance curves. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem intervalIntegrable_projectedClockForcing {f g : ℝ → ℝ}
    {S M R A₀ A₁ B₁ Bcrude U₃ : ℝ}
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hBc : 0 ≤ Bcrude) (hU₃ : 0 ≤ U₃)
    (hf : Measurable (fun s : Icc (0 : ℝ) S ↦ f s.1))
    (hg : Measurable (fun s : Icc (0 : ℝ) S ↦ g s.1))
    (hF : ∀ s ∈ Icc 0 S, 0 ≤ f s ∧ f s ≤ M) (hG : ∀ s ∈ Icc 0 S, 0 ≤ g s ∧ g s ≤ R)
    {T : ℝ} (hT : T ∈ Icc 0 S) :
    IntervalIntegrable (fun u ↦ g u+(A₀^2+A₀*f u+Real.exp (-2*(T-u))*(f u)^2)) volume 0 T ∧
      IntervalIntegrable (fun u ↦ (2*U₃+4*((A₁+f u)*min Bcrude (B₁+g u)))*Real.exp (-2*(T-u))) volume 0 T := by
  let e (u : Icc (0 : ℝ) T) : Icc (0 : ℝ) S := ⟨u.1,Icc_subset_Icc_right hT.2 u.2⟩
  have he : Measurable e := measurable_subtype_coe.subtype_mk
  have hf' : Measurable (fun u : Icc (0 : ℝ) T ↦ f u.1) := hf.comp he
  have hg' : Measurable (fun u : Icc (0 : ℝ) T ↦ g u.1) := hg.comp he
  let w (u : ℝ) := Real.exp (-2*(T-u))
  have hw (u : ℝ) (hu : u ≤ T) : 0 ≤ w u ∧ w u ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  have hw' : Measurable (fun u : Icc (0 : ℝ) T ↦ w u.1) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub measurable_subtype_coe))
  have hM : 0 ≤ M := (hF 0 ⟨le_rfl,hT.1.trans hT.2⟩).1.trans (hF 0 ⟨le_rfl,hT.1.trans hT.2⟩).2
  refine ⟨?_,?_⟩
  · refine intervalIntegrable_of_subtype_measurable_bounded (M := R+(A₀^2+A₀*M+M^2)) hT.1 _
      (hg'.add ((measurable_const.add (hf'.const_mul A₀)).add (hw'.mul (hf'.pow_const 2)))) ?_
    intro u hu
    have hfu := hF u (Icc_subset_Icc_right hT.2 hu)
    have hgu := hG u (Icc_subset_Icc_right hT.2 hu)
    rw [Real.norm_of_nonneg (add_nonneg hgu.1 (add_nonneg
      (add_nonneg (sq_nonneg _) (mul_nonneg hA₀ hfu.1)) (mul_nonneg (hw u hu.2).1 (sq_nonneg _))))]
    exact add_le_add hgu.2 (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hfu.2 hA₀) _)
      ((mul_le_of_le_one_left (sq_nonneg _) (hw u hu.2).2).trans (pow_le_pow_left₀ hfu.1 hfu.2 2)))
  · let Q (u : ℝ) := (A₁+f u)*min Bcrude (B₁+g u)
    have hQm : Measurable (fun u : Icc (0 : ℝ) T ↦ Q u.1) :=
      (measurable_const.add hf').mul (measurable_const.min (measurable_const.add hg'))
    refine intervalIntegrable_of_subtype_measurable_bounded (M := 2*U₃+4*((A₁+M)*Bcrude)) hT.1 _
      ((measurable_const.add (hQm.const_mul 4)).mul hw') ?_
    intro u hu
    have hfu := hF u (Icc_subset_Icc_right hT.2 hu)
    have hgu := hG u (Icc_subset_Icc_right hT.2 hu)
    have hQ₀ : 0 ≤ Q u := mul_nonneg (add_nonneg hA₁ hfu.1) (le_min hBc (add_nonneg hB₁ hgu.1))
    have hQ₁ : Q u ≤ (A₁+M)*Bcrude := (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (add_nonneg hA₁ hfu.1)).trans (mul_le_mul_of_nonneg_right (add_le_add_left hfu.2 A₁) hBc)
    have hN : 0 ≤ 2*U₃+4*Q u := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hN (hw u hu.2).1)]
    exact (mul_le_of_le_one_right hN (hw u hu.2).2).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hQ₁ (by norm_num)) _)

end FixedMass
