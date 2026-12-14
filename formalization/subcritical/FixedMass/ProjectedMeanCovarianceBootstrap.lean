import FixedMass.ProjectedMeanCovarianceTransient

/-! Closing the projected mean/covariance bounds while the two
diagonal masses are inside their bootstrap bands. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1500000 in
theorem projectedMeanCovariance_bootstrap {f z : ℝ → ℝ}
    {S M A B Bcrude η δ₁ δ₂ J K₁ C₁ C₂ Cq : ℝ}
    (hS : 0 ≤ S) (hA : 0 ≤ A) (hB : 0 ≤ B) (hBc : 0 ≤ Bcrude) (hη : 0 ≤ η)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hJ : 0 ≤ J) (hK₁ : 0 ≤ K₁)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCq : 0 ≤ Cq) (hSmall : Cq*M ≤ 1)
    (hF : ∀ s ∈ Icc 0 S, 0 ≤ f s ∧ f s ≤ M)
    (hfI : IntervalIntegrable f volume 0 S) (hzI : IntervalIntegrable z volume 0 S)
    (hQ : ∀ s ∈ Icc 0 S, IntervalIntegrable
      (fun u ↦ Real.exp (-2*(s-u))*(f u)^2) volume 0 s)
    (hN : ∀ s ∈ Icc 0 S, IntervalIntegrable
      (fun u ↦ Real.exp (-2*(s-u))*(η+(A+f u)*min Bcrude (B+z u))) volume 0 s)
    (hLinear : ∀ s ∈ Icc 0 S, ∀ b : ℝ, IntervalIntegrable
      (fun u ↦ Real.exp (-2*(s-u))*(η+A*b+b*f u)) volume 0 s)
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
  intro b δ K F
  have hM : 0 ≤ M := (hF 0 ⟨le_rfl,hS⟩).1.trans (hF 0 ⟨le_rfl,hS⟩).2
  let w (s u : ℝ) := Real.exp (-2*(s-u))
  have hw (s u : ℝ) : 0 ≤ w s u := (Real.exp_pos _).le
  have hc (s : ℝ) : Continuous (w s) := Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub continuous_id))
  have hConst (s : ℝ) (hs : s ∈ Icc 0 S) (D : ℝ) (hD : 0 ≤ D)
      (hLe : ∀ u ∈ Icc 0 s, η+(A+f u)*min Bcrude (B+z u) ≤ D) :
      (∫ u in (0 : ℝ)..s,w s u*(η+(A+f u)*min Bcrude (B+z u))) ≤ D/2 := by
    have hI : IntervalIntegrable (fun u ↦ w s u*D) volume 0 s :=
      ((hc s).mul continuous_const).intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on hs.1 (hN s hs) hI
      (fun u hu ↦ mul_le_mul_of_nonneg_left (hLe u hu) (hw s u))
    rw [intervalIntegral.integral_mul_const] at h
    exact h.trans ((mul_le_mul_of_nonneg_right
      (integral_exp_decay_le (s := s) (α := 2) (by norm_num)) hD).trans_eq (by ring))
  have hCoarse (s : ℝ) (hs : s ∈ Icc 0 S) :
      z s ≤ δ₂*Real.exp (-2*s)+J+C₂*(η+(A+M)*Bcrude)/2 := by
    have h := hConst s hs (η+(A+M)*Bcrude) (add_nonneg hη (mul_nonneg (add_nonneg hA hM) hBc))
      fun u hu ↦ by
        have hf := hF u (Icc_subset_Icc_right hs.2 hu)
        refine add_le_add_left ((mul_le_mul_of_nonneg_left (min_le_left _ _)
          (add_nonneg hA hf.1)).trans ?_) _
        exact mul_le_mul_of_nonneg_right (add_le_add_left hf.2 _) hBc
    exact (hZ s hs).trans ((add_le_add_left (mul_le_mul_of_nonneg_left h hC₂) _).trans_eq (by ring))
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hBound (u : ℝ) (hu : u ∈ Icc 0 S) :
      min Bcrude (B+z u) ≤ b+δ₂*Real.exp (-2*u) := by
    refine (min_le_right _ _).trans ((add_le_add_left (hCoarse u hu) _).trans_eq ?_)
    dsimp only [b]
    ring
  let E (s : ℝ) := (C₂*δ₂*(A+M))*(s*Real.exp (-2*s))
  let D := C₂*δ₂*(A+M)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC₂ hδ₂) (add_nonneg hA hM)
  have hEc : Continuous E := continuous_const.mul (continuous_id.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hEI : IntervalIntegrable E volume 0 S := hEc.intervalIntegrable _ _
  have hED (s : ℝ) (hs : s ∈ Icc 0 S) : (∫ u in (0 : ℝ)..s,E u) ≤ D := by
    change (∫ u in (0 : ℝ)..s,D*(u*Real.exp (-2*u))) ≤ D
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_clock_double_decay_bound hs.1) hD).trans_eq (mul_one D)
  have hGain (s : ℝ) (hs : s ∈ Icc 0 S) : z s ≤ δ₂*Real.exp (-2*s)+J+
      C₂*(∫ u in (0 : ℝ)..s,w s u*(η+A*b+b*f u))+E s := by
    let F₁ (u : ℝ) := w s u*(η+A*b+b*f u)
    let F₂ (u : ℝ) := (δ₂*(A+M))*(w s u*Real.exp (-2*u))
    have hC : Continuous F₂ := continuous_const.mul ((hc s).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have h := intervalIntegral.integral_mono_on hs.1 (hN s hs)
      ((hLinear s hs b).add (hC.intervalIntegrable _ _)) fun u hu ↦ by
        have hu' := Icc_subset_Icc_right hs.2 hu
        have hfu := hF u hu'
        have hh := mul_le_mul_of_nonneg_left (hBound u hu') (add_nonneg hA hfu.1)
        have hδ : (A+f u)*(δ₂*Real.exp (-2*u)) ≤ (A+M)*(δ₂*Real.exp (-2*u)) :=
          mul_le_mul_of_nonneg_right (add_le_add_left hfu.2 A)
            (mul_nonneg hδ₂ (Real.exp_pos (-2*u)).le)
        have hP : (A+f u)*min Bcrude (B+z u) ≤ (A+f u)*b+(A+M)*(δ₂*Real.exp (-2*u)) := by
          rw [mul_add] at hh
          exact hh.trans (add_le_add_left hδ _)
        refine (mul_le_mul_of_nonneg_left (add_le_add_left hP η) (hw s u)).trans_eq ?_
        dsimp only [F₁,F₂]
        ring
    change (∫ u in (0 : ℝ)..s,w s u*(η+(A+f u)*min Bcrude (B+z u))) ≤
      ∫ u in (0 : ℝ)..s,F₁ u+F₂ u at h
    rw [intervalIntegral.integral_add (hLinear s hs b) (hC.intervalIntegrable _ _)] at h
    have hF₂ : (∫ u in (0 : ℝ)..s,F₂ u) = (δ₂*(A+M))*(s*Real.exp (-2*s)) := by
      dsimp only [F₂,w]
      rw [intervalIntegral.integral_const_mul,integral_clock_double_decay]
    rw [hF₂] at h
    refine (hZ s hs).trans ((add_le_add_left (mul_le_mul_of_nonneg_left h hC₂) _).trans_eq ?_)
    dsimp only [E,F₁,w]
    ring
  have h₁ := projectedMeanCovariance_closure_with_transient hS hδ₁ hδ₂ hJ
    (add_nonneg hη (mul_nonneg hA hb)) hD hK₁ hb hC₁ hC₂ hCq hSmall hF hfI hzI hEI hED hQ
    (fun s hs ↦ hLinear s hs b) hGain hY
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hFle (s : ℝ) (hs : s ∈ Icc 0 S) : f s ≤ F :=
    (h₁ s hs).1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))) (by positivity))
  have hF₀ : 0 ≤ F := by dsimp only [F]; positivity
  intro s hs
  refine ⟨hFle s hs,?_⟩
  have hh := hConst s hs (η+(A+F)*(b+δ₂))
    (add_nonneg hη (mul_nonneg (add_nonneg hA hF₀) (add_nonneg hb hδ₂))) (fun u hu ↦ by
      have hu' := Icc_subset_Icc_right hs.2 hu
      have he : δ₂*Real.exp (-2*u) ≤ δ₂ := mul_le_of_le_one_right hδ₂
        (Real.exp_le_one_iff.mpr (by linarith only [hu.1]))
      have hB' := (hBound u hu').trans (add_le_add_left he _)
      exact add_le_add_left ((mul_le_mul_of_nonneg_left hB' (add_nonneg hA (hF u hu').1)).trans
        (mul_le_mul_of_nonneg_right (add_le_add_left (hFle u hu') _) (add_nonneg hb hδ₂))) _)
  exact (hZ s hs).trans ((add_le_add_left (mul_le_mul_of_nonneg_left hh hC₂) _).trans_eq (by ring))

end FixedMass
