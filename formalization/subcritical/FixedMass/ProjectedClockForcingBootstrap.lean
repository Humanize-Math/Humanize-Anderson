import FixedMass.ProjectedClockForcingIntegrable
import FixedMass.ProjectedMeanCovarianceMeasurableBootstrap

/-! Closing the two actual source shapes used by the physical
projected clock estimates. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1700000 in
theorem projectedClockForcing_bootstrap {f g : ℝ → ℝ}
    {S M R A₀ A₁ B₁ Bcrude U₃ D₁ D₂ J₁ J₂ C₁ C₂ : ℝ}
    (hS : 0 ≤ S) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁)
    (hBc : 0 ≤ Bcrude) (hU₃ : 0 ≤ U₃) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hJ₁ : 0 ≤ J₁) (hJ₂ : 0 ≤ J₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hSmall : C₁*M ≤ 1)
    (hF : ∀ s ∈ Icc 0 S, 0 ≤ f s ∧ f s ≤ M) (hG : ∀ s ∈ Icc 0 S, 0 ≤ g s ∧ g s ≤ R)
    (hf : Measurable (fun s : Icc (0 : ℝ) S ↦ f s.1))
    (hg : Measurable (fun s : Icc (0 : ℝ) S ↦ g s.1))
    (hy : ∀ T ∈ Icc 0 S, f T ≤ D₁+C₁*(∫ u in (0 : ℝ)..T,
      g u+(A₀^2+A₀*f u+Real.exp (-2*(T-u))*(f u)^2))+J₁)
    (hz : ∀ T ∈ Icc 0 S, g T ≤ D₂*Real.exp (-2*T)+C₂*(∫ u in (0 : ℝ)..T,
      (2*U₃+4*((A₁+f u)*min Bcrude (B₁+g u)))*Real.exp (-2*(T-u)))+J₂) :
    let b := B₁+J₂+(4*C₂)*(U₃/2+(A₁+M)*Bcrude)/2
    let E := D₁+J₁+C₁*A₀^2*S+C₁*((4*C₂)*D₂*(A₁+M))+
      C₁*(D₂/2+(J₂+(4*C₂)*(U₃/2+A₁*b)/2)*S)
    let K := C₁*A₀+C₁*((4*C₂)*b/2)
    let F := 2*E*Real.exp (2*K*S)
    ∀ T ∈ Icc 0 S, f T ≤ F ∧ g T ≤ D₂*Real.exp (-2*T)+J₂+
      (4*C₂)*(U₃/2+(A₁+F)*(b+D₂))/2 := by
  intro b E K F
  let d := D₁+J₁+C₁*A₀^2*S
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hfI : IntervalIntegrable f volume 0 S := intervalIntegrable_of_subtype_measurable_bounded
    (M := M) hS f hf (fun s hs ↦ (Real.norm_of_nonneg (hF s hs).1).symm ▸ (hF s hs).2)
  have hgI : IntervalIntegrable g volume 0 S := intervalIntegrable_of_subtype_measurable_bounded
    (M := R) hS g hg (fun s hs ↦ (Real.norm_of_nonneg (hG s hs).1).symm ▸ (hG s hs).2)
  have hY (T : ℝ) (hT : T ∈ Icc 0 S) : f T ≤ d+C₁*(∫ u in (0 : ℝ)..T,g u)+
      (C₁*A₀)*(∫ u in (0 : ℝ)..T,f u)+C₁*(∫ u in (0 : ℝ)..T,Real.exp (-2*(T-u))*(f u)^2) := by
    have hSet : uIcc (0 : ℝ) T ⊆ uIcc 0 S := by
      rw [uIcc_of_le hT.1,uIcc_of_le hS]
      exact Icc_subset_Icc_right hT.2
    have hQuad : IntervalIntegrable (fun u ↦ Real.exp (-2*(T-u))*(f u)^2) volume 0 T := by
      have h := (intervalIntegrable_projectedClockForcing (g := fun _ ↦ 0) (R := 0)
        (A₀ := 0) (A₁ := 0) (B₁ := 0) (Bcrude := 0) (U₃ := 0) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hf measurable_const hF (fun _ _ ↦ ⟨le_rfl,le_rfl⟩) hT).1
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,zero_add] using h
    let b₀ (u : ℝ) := g u+A₀^2+A₀*f u
    have hBI : IntervalIntegrable b₀ volume 0 T :=
      ((hgI.mono_set hSet).add intervalIntegrable_const).add ((hfI.mono_set hSet).const_mul _)
    have hK : (fun u ↦ g u+(A₀^2+A₀*f u+Real.exp (-2*(T-u))*(f u)^2)) =
        fun u ↦ b₀ u+Real.exp (-2*(T-u))*(f u)^2 := funext fun _ ↦ by dsimp only [b₀]; ring
    have h := hy T hT
    rw [hK,intervalIntegral.integral_add hBI hQuad] at h
    unfold b₀ at h
    rw [intervalIntegral.integral_add ((hgI.mono_set hSet).add intervalIntegrable_const)
        ((hfI.mono_set hSet).const_mul A₀),
      intervalIntegral.integral_add (hgI.mono_set hSet) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
    refine h.trans ?_
    have hLeap := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT.2 (sq_nonneg A₀)) hC₁
    dsimp only [d]
    nlinarith only [hLeap]
  have hZ (T : ℝ) (hT : T ∈ Icc 0 S) : g T ≤ D₂*Real.exp (-2*T)+J₂+
      (4*C₂)*(∫ u in (0 : ℝ)..T,Real.exp (-2*(T-u))*(U₃/2+(A₁+f u)*min Bcrude (B₁+g u))) := by
    have he : (fun u ↦ (2*U₃+4*((A₁+f u)*min Bcrude (B₁+g u)))*Real.exp (-2*(T-u))) =
        fun u ↦ 4*(Real.exp (-2*(T-u))*(U₃/2+(A₁+f u)*min Bcrude (B₁+g u))) :=
      funext fun _ ↦ by ring
    refine (hz T hT).trans_eq ?_
    rw [he,intervalIntegral.integral_const_mul]
    ring
  exact projectedMeanCovariance_bootstrap_of_measurable hS hA₁ hB₁ hBc
    (div_nonneg hU₃ (by norm_num)) hd hD₂ hJ₂ (mul_nonneg hC₁ hA₀) hC₁
    (mul_nonneg (by norm_num) hC₂) hC₁ hSmall hF hG hf hg hZ hY

end FixedMass
