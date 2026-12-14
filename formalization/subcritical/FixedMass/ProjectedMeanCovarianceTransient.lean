import FixedMass.ProjectedMeanCovarianceClosure

/-! The transient from the initial covariance can enter the coupled
Volterra bounds through its integrated size. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 950000 in
theorem projectedMeanCovariance_closure_with_transient {f g E : ℝ → ℝ}
    {S M δ₁ δ₂ J η K₁ K₂ C₁ C₂ Cq D : ℝ}
    (hS : 0 ≤ S) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hJ : 0 ≤ J) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCq : 0 ≤ Cq)
    (hSmall : Cq*M ≤ 1) (hf : ∀ s ∈ Icc 0 S, 0 ≤ f s ∧ f s ≤ M)
    (hfI : IntervalIntegrable f volume 0 S) (hgI : IntervalIntegrable g volume 0 S)
    (hEI : IntervalIntegrable E volume 0 S)
    (hED : ∀ s ∈ Icc 0 S, (∫ u in (0 : ℝ)..s,E u) ≤ D)
    (hQ : ∀ s ∈ Icc 0 S, IntervalIntegrable
      (fun u ↦ Real.exp (-2*(s-u))*(f u)^2) volume 0 s)
    (hZ : ∀ s ∈ Icc 0 S, IntervalIntegrable
      (fun u ↦ Real.exp (-2*(s-u))*(η+K₂*f u)) volume 0 s)
    (hG : ∀ s ∈ Icc 0 S, g s ≤ δ₂*Real.exp (-2*s)+J+
      C₂*(∫ u in (0 : ℝ)..s,Real.exp (-2*(s-u))*(η+K₂*f u))+E s)
    (hF : ∀ s ∈ Icc 0 S, f s ≤ δ₁+C₁*(∫ u in (0 : ℝ)..s,g u)+K₁*(∫ u in (0 : ℝ)..s,f u)+
      Cq*(∫ u in (0 : ℝ)..s,Real.exp (-2*(s-u))*(f u)^2)) :
    let δ := δ₁+C₁*D+C₁*(δ₂/2+(J+C₂*η/2)*S)
    let K := K₁+C₁*(C₂*K₂/2)
    ∀ s ∈ Icc 0 S, f s ≤ 2*δ*Real.exp (2*K*s) ∧
      g s ≤ δ₂*Real.exp (-2*s)+J+C₂*(η+K₂*(2*δ*Real.exp (2*K*s)))/2+E s := by
  intro δ K
  let g' (s : ℝ) := g s-E s
  have hg'I : IntervalIntegrable g' volume 0 S := hgI.sub hEI
  have hG' (s : ℝ) (hs : s ∈ Icc 0 S) : g' s ≤ δ₂*Real.exp (-2*s)+J+
      C₂*(∫ u in (0 : ℝ)..s,Real.exp (-2*(s-u))*(η+K₂*f u)) :=
    (sub_le_iff_le_add).2 (hG s hs)
  have hF' (s : ℝ) (hs : s ∈ Icc 0 S) :
      f s ≤ δ₁+C₁*D+C₁*(∫ u in (0 : ℝ)..s,g' u)+K₁*(∫ u in (0 : ℝ)..s,f u)+
        Cq*(∫ u in (0 : ℝ)..s,Real.exp (-2*(s-u))*(f u)^2) := by
    have hSet : uIcc (0 : ℝ) s ⊆ uIcc 0 S := by
      rw [uIcc_of_le hs.1,uIcc_of_le hS]
      exact Icc_subset_Icc_right hs.2
    have hInt : (∫ u in (0 : ℝ)..s,g u) = (∫ u in (0 : ℝ)..s,g' u)+(∫ u in (0 : ℝ)..s,E u) := by
      rw [show g = (fun u ↦ g' u+E u) from funext fun u ↦ (sub_add_cancel _ _).symm,
        intervalIntegral.integral_add (hg'I.mono_set hSet) (hEI.mono_set hSet)]
    refine (hF s hs).trans ?_
    rw [hInt]
    have h := mul_le_mul_of_nonneg_left (hED s hs) hC₁
    nlinarith only [h]
  have h := projectedMeanCovariance_closure hS (add_nonneg hδ₁ (mul_nonneg hC₁ hD))
    hδ₂ hJ hη hK₁ hK₂ hC₁ hC₂ hCq hSmall hf hfI hg'I hQ hZ hG' hF'
  intro s hs
  refine ⟨?_,?_⟩
  · exact (h s hs).1
  · exact (sub_le_iff_le_add).1 (h s hs).2

theorem integral_clock_double_decay (s : ℝ) :
    (∫ u in (0 : ℝ)..s,Real.exp (-2*(s-u))*Real.exp (-2*u)) = s*Real.exp (-2*s) := by
  have h : (fun u : ℝ ↦ Real.exp (-2*(s-u))*Real.exp (-2*u)) = fun _ ↦ Real.exp (-2*s) := by
    funext u
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem integral_clock_double_decay_bound {s : ℝ} (hs : 0 ≤ s) :
    (∫ u in (0 : ℝ)..s,u*Real.exp (-2*u)) ≤ 1 := by
  have hC : Continuous (fun u : ℝ ↦ u*Real.exp (-2*u)) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hC' : Continuous (fun u : ℝ ↦ Real.exp (-u)) := Real.continuous_exp.comp continuous_neg
  have hI : IntervalIntegrable (fun u : ℝ ↦ u*Real.exp (-2*u)) volume 0 s := hC.intervalIntegrable _ _
  have hI' : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u)) volume 0 s := hC'.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hs hI hI' fun u _ ↦ by
      have h := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u))
        (Real.exp_pos (-2*u)).le
      rwa [← Real.exp_add,show u+ -2*u = -u by ring] at h
  have hD (u : ℝ) : HasDerivAt (fun v : ℝ ↦ -Real.exp (-v)) (Real.exp (-u)) u := by
    simpa only [id_eq,mul_neg,mul_one,neg_neg] using (((hasDerivAt_id u).neg).exp.neg)
  refine h.trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hD u) hI',neg_zero,
    Real.exp_zero]
  linarith only [Real.exp_pos (-s)]

end FixedMass
