import PAM4D.UVOrderedDiagramNorm

/-!
# Positive ultraviolet majorants on the real heat ray
-/

open Filter Function MeasureTheory Finset Set
open scoped BigOperators Classical ENNReal Polynomial

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

private theorem boundedDampedIntegral_norm_le {μ : Measure ℝ} (p : ℝ → ℝ) (f : ℝ → ℂ)
    (hpm : Measurable p) (hp : ∀ t, 0 ≤ p t) (m : ℝ) (hm : 0 ≤ m)
    (ht : ∀ᵐ t ∂μ, t ∈ Ioc (0:ℝ) 1)
    (hf : (fun t => ‖f t‖) =ᵐ[μ] fun t => Real.exp (-m*t)*p t) :
    ‖∫ t, f t ∂μ‖ ≤ ∫ t, p t ∂μ := by
  by_cases hI : Integrable p μ
  · refine (norm_integral_le_integral_norm f).trans ?_
    rw [integral_congr_ae hf]
    apply integral_mono_of_nonneg
    · exact .of_forall fun t => mul_nonneg (Real.exp_nonneg _) (hp t)
    · exact hI
    · filter_upwards [ht] with t h
      exact mul_le_of_le_one_left (hp t) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) h.1.le))
  · have hNo : ¬ Integrable f μ := by
      intro hF
      apply hI
      refine (hF.norm.const_mul (Real.exp m)).mono' hpm.aestronglyMeasurable ?_
      filter_upwards [ht,hf] with t ht hnorm
      rw [Real.norm_of_nonneg (hp t),hnorm,← mul_assoc,← Real.exp_add]
      have hExp : 0 ≤ m + -m*t := by
        rw [show m + -m*t = m*(1-t) by ring]
        exact mul_nonneg hm (sub_nonneg.mpr ht.2)
      exact le_mul_of_one_le_left (hp t) (Real.one_le_exp_iff.mpr hExp)
    rw [integral_undef hNo,integral_undef hI,norm_zero]

set_option maxHeartbeats 650000 in
/-- On the real ray the massive unit propagator is bounded by the
common massless propagator. This treats the diagonal using the actual
Bochner integral convention and needs no boundedness at the origin. -/
theorem angledHeatPath4_real_norm_le_massless (m : ℂ) (hm : 0 ≤ m.re) (x : T) :
    ‖angledHeatPath4 L 1 m 1 x‖ ≤ ‖angledHeatPath4 L 1 0 1 x‖ := by
  rw [angledHeatPath4_one,angledHeatPath4_one]
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let p : ℝ → ℝ := fun t => compactTorusHeat4 L t x
  let f : ℝ → ℂ := fun t => heatPathIntegrand4 L m t x
  let g : ℝ → ℂ := fun t => heatPathIntegrand4 L 0 t x
  have hp (t : ℝ) : 0 ≤ p t := by
    change 0 ≤ periodHeat4Real L t (torusRepresentative4 L x)
    exact periodHeat4Real_nonneg L t (torusRepresentative4 L x)
  have hpx : Measurable (fun t : ℝ => (t,x)) := measurable_id.prodMk measurable_const
  have hpm : Measurable p := by
    have hJoint : Measurable (fun z : ℝ × T => compactTorusHeat4 L z.1 z.2) :=
      compactTorusHeat4_joint_measurable L
    have hComp := Measurable.comp hJoint hpx
    exact hComp
  have ht : ∀ᵐ t ∂μ, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hgm : g =ᵐ[μ] fun t => (p t : ℂ) := by
    refine .of_forall fun t => ?_
    simp only [g,p,heatPathIntegrand4,zero_mul,neg_zero,Complex.exp_zero,one_mul]
  have hf : (fun t => ‖f t‖) =ᵐ[μ] fun t => Real.exp (-(m.re)*t) * p t := by
    refine .of_forall fun t => ?_
    simp only [f,p,heatPathIntegrand4,norm_mul,
      Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.norm_real,Real.norm_of_nonneg (hp t)]
  have hgInt : (∫ t, g t ∂μ) = ((∫ t, p t ∂μ : ℝ) : ℂ) :=
    (integral_congr_ae hgm).trans integral_complex_ofReal
  have hgNorm : ‖∫ t, g t ∂μ‖ = ∫ t, p t ∂μ := by
    rw [hgInt,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg hp)]
  change ‖∫ t, f t ∂μ‖ ≤ ‖∫ t, g t ∂μ‖
  rw [hgNorm]
  exact boundedDampedIntegral_norm_le p f hpm hp m.re hm ht hf

/-- Every fixed diagram with distinct real-ray masses is bounded
pointwise in absolute value by the common massless diagram amplitude. -/
theorem uvArityDiagramAmplitude4_real_norm_le_massless {V : Type} [Fintype V]
    (m : V → ℂ) (hm : ∀ v, 0 ≤ (m v).re) (δ : ℝ) (x z : V → T)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (a : ∀ v, Fin (ℓ v+1) → T) :
    ‖uvArityDiagramAmplitude4 1 m δ x z φ ℓ p a‖ ≤
      ‖uvArityDiagramAmplitude4 1 (fun _ => 0) δ x z φ ℓ p a‖ := by
  unfold uvArityDiagramAmplitude4
  rw [norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_prod,norm_prod]
  apply prod_le_prod (fun v _ => norm_nonneg _)
  intro v _
  unfold uvPhysicalChainHeatAmplitude4
  simp only [norm_mul,norm_prod]
  gcongr
  exact angledHeatPath4_real_norm_le_massless (m v) (hm v) _

/-- The positive kernel majorant in the same graph representation
preserves full weighted mass exactly. -/
theorem uvFullDiagramMass_absolute_kernel4 {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℝ) (root : V) (mandatory covariance : Finset (V × V))
    (kind : V × V → UVDiagramEdge) (J : UVDiagramEdge → T → ℂ) (x : T) :
    uvFullDiagramMass volume P root mandatory covariance kind (fun e d => (‖J e d‖ : ℂ)) x =
      uvFullDiagramMass volume P root mandatory covariance kind J x := by
  unfold uvFullDiagramMass
  apply lintegral_congr
  intro z
  simp only [norm_mul,norm_prod,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

end PAM4D
