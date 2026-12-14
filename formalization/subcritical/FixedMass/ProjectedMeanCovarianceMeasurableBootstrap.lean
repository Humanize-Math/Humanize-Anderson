import FixedMass.ProjectedMeanCovarianceBootstrap
import FixedMass.ScreeningClockIntegrable

/-! The projected Volterra closure on bounded measurable physical
clock curves, with the time-integrability requirements discharged. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1500000 in
theorem projectedMeanCovariance_bootstrap_of_measurable {f z : ℝ → ℝ}
    {S M R A B Bcrude η δ₁ δ₂ J K₁ C₁ C₂ Cq : ℝ}
    (hS : 0 ≤ S) (hA : 0 ≤ A) (hB : 0 ≤ B) (hBc : 0 ≤ Bcrude) (hη : 0 ≤ η)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hJ : 0 ≤ J) (hK₁ : 0 ≤ K₁)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCq : 0 ≤ Cq) (hSmall : Cq*M ≤ 1)
    (hF : ∀ s ∈ Icc 0 S, 0 ≤ f s ∧ f s ≤ M) (hG : ∀ s ∈ Icc 0 S, 0 ≤ z s ∧ z s ≤ R)
    (hf : Measurable (fun s : Icc (0 : ℝ) S ↦ f s.1))
    (hz : Measurable (fun s : Icc (0 : ℝ) S ↦ z s.1))
    (hZ : ∀ s ∈ Icc 0 S, z s ≤ δ₂*Real.exp (-2*s)+J+
      C₂*(∫ u in (0 : ℝ)..s,Real.exp (-2*(s-u))*(η+(A+f u)*min Bcrude (B+z u))))
    (hY : ∀ s ∈ Icc 0 S, f s ≤ δ₁+C₁*(∫ u in (0 : ℝ)..s,z u)+K₁*(∫ u in (0 : ℝ)..s,f u)+
      Cq*(∫ u in (0 : ℝ)..s,Real.exp (-2*(s-u))*(f u)^2)) :
    let b := B+J+C₂*(η+(A+M)*Bcrude)/2
    let δ := δ₁+C₁*(C₂*δ₂*(A+M))+C₁*(δ₂/2+(J+C₂*(η+A*b)/2)*S)
    let K := K₁+C₁*(C₂*b/2)
    let F := 2*δ*Real.exp (2*K*S)
    ∀ s ∈ Icc 0 S, f s ≤ F ∧ z s ≤ δ₂*Real.exp (-2*s)+J+
      C₂*(η+(A+F)*(b+δ₂))/2 := by
  have hM : 0 ≤ M := (hF 0 ⟨le_rfl,hS⟩).1.trans (hF 0 ⟨le_rfl,hS⟩).2
  have hfI : IntervalIntegrable f volume 0 S := intervalIntegrable_of_subtype_measurable_bounded hS f hf
    (fun s hs ↦ (Real.norm_of_nonneg (hF s hs).1).symm ▸ (hF s hs).2)
  have hzI : IntervalIntegrable z volume 0 S := intervalIntegrable_of_subtype_measurable_bounded hS z hz
    (fun s hs ↦ (Real.norm_of_nonneg (hG s hs).1).symm ▸ (hG s hs).2)
  let w (s u : ℝ) := Real.exp (-2*(s-u))
  have hW (s u : ℝ) (hu : u ≤ s) : 0 ≤ w s u ∧ w s u ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  have hWm (s : ℝ) : Measurable (fun u : Icc (0 : ℝ) s ↦ w s u.1) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub measurable_subtype_coe))
  have hRestricted (s : ℝ) (hs : s ∈ Icc 0 S) :
      Measurable (fun u : Icc (0 : ℝ) s ↦ f u.1) ∧ Measurable (fun u : Icc (0 : ℝ) s ↦ z u.1) := by
    let i (u : Icc (0 : ℝ) s) : Icc (0 : ℝ) S := ⟨u.1,Icc_subset_Icc_right hs.2 u.2⟩
    have hi : Measurable i := measurable_subtype_coe.subtype_mk
    exact ⟨hf.comp hi,hz.comp hi⟩
  refine projectedMeanCovariance_bootstrap hS hA hB hBc hη hδ₁ hδ₂ hJ hK₁ hC₁ hC₂ hCq
    hSmall hF hfI hzI ?_ ?_ ?_ hZ hY
  · intro s hs
    refine intervalIntegrable_of_subtype_measurable_bounded (M := M^2) hs.1 _ ((hWm s).mul
      ((hRestricted s hs).1.pow_const 2)) ?_
    intro u hu
    have hfu := hF u (Icc_subset_Icc_right hs.2 hu)
    rw [Real.norm_of_nonneg (mul_nonneg (hW s u hu.2).1 (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (hW s u hu.2).2).trans
      (pow_le_pow_left₀ hfu.1 hfu.2 2)
  · intro s hs
    have hm : Measurable (fun u : Icc (0 : ℝ) s ↦ η+(A+f u.1)*min Bcrude (B+z u.1)) :=
      measurable_const.add ((measurable_const.add (hRestricted s hs).1).mul
        (measurable_const.min (measurable_const.add (hRestricted s hs).2)))
    refine intervalIntegrable_of_subtype_measurable_bounded (M := η+(A+M)*Bcrude)
      hs.1 _ ((hWm s).mul hm) ?_
    intro u hu
    have hfu := hF u (Icc_subset_Icc_right hs.2 hu)
    have hzu := hG u (Icc_subset_Icc_right hs.2 hu)
    have hMin : 0 ≤ min Bcrude (B+z u) := le_min hBc (add_nonneg hB hzu.1)
    have hNon : 0 ≤ η+(A+f u)*min Bcrude (B+z u) := add_nonneg hη (mul_nonneg (add_nonneg hA hfu.1) hMin)
    rw [Real.norm_of_nonneg (mul_nonneg (hW s u hu.2).1 hNon)]
    exact (mul_le_of_le_one_left hNon (hW s u hu.2).2).trans
      (add_le_add_left (mul_le_mul (add_le_add_left hfu.2 A) (min_le_left _ _) hMin (add_nonneg hA hM)) η)
  · intro s hs b
    have hm : Measurable (fun u : Icc (0 : ℝ) s ↦ η+A*b+b*f u.1) :=
      measurable_const.add ((hRestricted s hs).1.const_mul b)
    refine intervalIntegrable_of_subtype_measurable_bounded (M := η+‖b‖*(A+M))
      hs.1 _ ((hWm s).mul hm) ?_
    intro u hu
    have hfu := hF u (Icc_subset_Icc_right hs.2 hu)
    rw [norm_mul,Real.norm_of_nonneg (hW s u hu.2).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hW s u hu.2).2).trans ?_
    rw [show η+A*b+b*f u = η+b*(A+f u) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Real.norm_of_nonneg hη,Real.norm_of_nonneg (add_nonneg hA hfu.1)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hfu.2 A) (norm_nonneg _)) η

end FixedMass
