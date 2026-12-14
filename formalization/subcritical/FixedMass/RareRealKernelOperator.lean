import FixedMass.RareComplexKernelSchur

/-! A complex kernel with a finite Schur bound defines a real L²
operator by taking the real part after integration. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
theorem exists_rareRealKernelOperator_of_schur
    {K : Coordinates 4 × Coordinates 4 → ℂ} (hK : Measurable K)
    {k : Coordinates 4 × Coordinates 4 → ℝ} (hk : Measurable k) (hDom : ∀ z, ‖K z‖ ≤ k z)
    {D C : ℝ} (hD : ∀ z, k z ≤ D) (hC : 0 < C)
    (hRowInt : ∀ x, Integrable (fun y => k (x,y)))
    (hColInt : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), Integrable (fun x => k (x,y)))
    (hRow : ∀ x, (∫ y, k (x,y)) ≤ C)
    (hCol : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), (∫ x, k (x,y)) ≤ C) :
    ∃ T : EuclideanRealL2 →L[ℝ] EuclideanRealL2, ‖T‖ ≤ C ∧
      ∀ u : EuclideanRealL2, ⇑(T u) =ᵐ[volume] (fun x ↦ (∫ y,K (x,y)*(u y:ℂ)).re) := by
  let G (u : EuclideanRealL2) (x : Coordinates 4) := ∫ y,K (x,y)*(u y:ℂ)
  have hG (u : EuclideanRealL2) : Measurable (G u) :=
    (hK.mul ((Complex.continuous_ofReal.measurable.comp (Lp.stronglyMeasurable u).measurable).comp
      measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hSchur (u : EuclideanRealL2) :
      (∀ x, Integrable (fun y => K (x,y)*(u y:ℂ))) ∧ Integrable (fun x ↦ ‖G u x‖^2) ∧
        (∫ x,‖G u x‖^2) ≤ C^2*‖u‖^2 := by
    obtain ⟨hI,hV,h⟩ := integral_sq_apply_complex_kernel_le_of_schur hK hk hDom hD hC hRowInt hColInt hRow hCol
      (Lp.stronglyMeasurable u).measurable
      ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))
    exact ⟨hI,hV,h.trans_eq (congrArg (C^2*·) (rareL2_integral_sq u))⟩
  let A (u : EuclideanRealL2) (x : Coordinates 4) := (G u x).re
  have hA (u : EuclideanRealL2) : Measurable (A u) := Complex.continuous_re.measurable.comp (hG u)
  have hA₂ (u : EuclideanRealL2) : Integrable (fun x ↦ (A u x)^2) := by
    refine (hSchur u).2.1.mono' ((hA u).pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (A u x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hLp (u : EuclideanRealL2) : MemLp (A u) 2 volume :=
    (memLp_two_iff_integrable_sq (hA u).aestronglyMeasurable).mpr (hA₂ u)
  let F (u : EuclideanRealL2) : EuclideanRealL2 := (hLp u).toLp (A u)
  have hF (u : EuclideanRealL2) : ⇑(F u) =ᵐ[volume] A u := (hLp u).coeFn_toLp
  have hNorm (u : EuclideanRealL2) : ‖F u‖ ≤ C*‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
    rw [mul_pow,← rareL2_integral_sq]
    have h := integral_congr_ae ((hF u).mono fun x hx ↦ congrArg (·^2) hx)
    rw [h]
    exact (integral_mono (hA₂ u) (hSchur u).2.1 fun x ↦ by
      rw [← sq_abs (A u x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _).trans (hSchur u).2.2
  have hAdd (u v : EuclideanRealL2) : F (u+v) = F u+F v := by
    apply Lp.ext
    filter_upwards [hF (u+v),hF u,hF v,Lp.coeFn_add (F u) (F v)] with x h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    change (∫ y,K (x,y)*((u+v) y:ℂ)).re = (∫ y,K (x,y)*(u y:ℂ)).re+(∫ y,K (x,y)*(v y:ℂ)).re
    have h : (fun y ↦ K (x,y)*((u+v) y:ℂ)) =ᵐ[volume]
        fun y ↦ K (x,y)*(u y:ℂ)+K (x,y)*(v y:ℂ) := by
      filter_upwards [Lp.coeFn_add u v] with y hy
      rw [hy,Pi.add_apply,Complex.ofReal_add,mul_add]
    rw [integral_congr_ae h,integral_add ((hSchur u).1 x) ((hSchur v).1 x),Complex.add_re]
  have hSmul (r : ℝ) (u : EuclideanRealL2) : F (r • u) = r • F u := by
    apply Lp.ext
    filter_upwards [hF (r • u),hF u,Lp.coeFn_smul r (F u)] with x h₁ h₂ h₃
    rw [h₁,h₃,Pi.smul_apply,h₂]
    change (∫ y,K (x,y)*((r • u) y:ℂ)).re = r*(∫ y,K (x,y)*(u y:ℂ)).re
    have h : (fun y ↦ K (x,y)*((r • u) y:ℂ)) =ᵐ[volume]
        fun y ↦ (r:ℂ)*(K (x,y)*(u y:ℂ)) := by
      filter_upwards [Lp.coeFn_smul r u] with y hy
      rw [hy,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_left_comm]
    rw [integral_congr_ae h,integral_const_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  let L : EuclideanRealL2 →ₗ[ℝ] EuclideanRealL2 :=
    { toFun := F
      map_add' := hAdd
      map_smul' := hSmul }
  let T : EuclideanRealL2 →L[ℝ] EuclideanRealL2 := L.mkContinuous C (fun u ↦ hNorm u)
  exact ⟨T,ContinuousLinearMap.opNorm_le_bound _ hC.le (fun u ↦ hNorm u),hF⟩

end FixedMass
