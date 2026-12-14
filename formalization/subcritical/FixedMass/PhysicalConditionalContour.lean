import FixedMass.PhysicalInverseLocalGaussianContour
import FixedMass.GaussianContourBound
import Mathlib.Analysis.BoundedVariation

/-! Conditional contour identity and domination for the finite collection
of histories of the physical comparison. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Interval NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalConditionalContour_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem integrable_abs_mul_centeredGaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun t : ℝ ↦ |t| * gaussianPDFReal 0 v t) := by
  have hv' : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hb : (0 : ℝ) < (2*(v : ℝ))⁻¹ := by positivity
  have h := (integrable_mul_exp_neg_mul_sq hb).norm.const_mul
    (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹
  convert h using 1
  ext t
  simp only [gaussianPDFReal_def,sub_zero,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hExp : -t ^ 2 / (2*(v : ℝ)) = -((2*(v : ℝ))⁻¹)*t^2 := by rw [div_eq_mul_inv]; ring
  rw [hExp]
  ring

private theorem tendsto_centeredGaussianPDFReal_atTop {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal 0 v) atTop (𝓝 0) := by
  have hv' : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hPow : Tendsto (fun t : ℝ ↦ t^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hNeg : -(2*(v : ℝ))⁻¹ < 0 := neg_neg_of_pos (by positivity)
  have hExp : Tendsto (fun t : ℝ ↦ Real.exp (-(2*(v : ℝ))⁻¹*t^2)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (hPow.atTop_mul_const_of_neg hNeg)
    change Tendsto (fun t : ℝ ↦ Real.exp (t ^ 2 * -(2*(v : ℝ))⁻¹)) atTop (𝓝 0) at h
    exact h.congr (fun t ↦ congrArg Real.exp (mul_comm _ _))
  have hEq (t : ℝ) : gaussianPDFReal 0 v t = (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹ *
      Real.exp (-(2*(v : ℝ))⁻¹*t^2) := by
    simp only [gaussianPDFReal_def,sub_zero,div_eq_mul_inv]
    congr 2
    ring
  rw [funext hEq]
  simpa only [mul_zero] using tendsto_const_nhds.mul hExp

private theorem gaussianPDFReal_centered_neg (v : ℝ≥0) (t : ℝ) :
    gaussianPDFReal 0 v (-t) = gaussianPDFReal 0 v t := by
  simp [gaussianPDFReal_def,neg_sq]

/-- Every fixed history weight meets the analytic contour hypotheses when
its conditional probability and its derivative are bounded. -/
theorem centeredGaussian_mul_probability_contour_hypotheses
    (v : ℝ≥0) (hv : v ≠ 0) {ℓ : ℝ≥0} (p p' : ℝ → ℝ)
    (hLip : LipschitzWith ℓ p) (hP : ∀ t, 0 ≤ p t ∧ p t ≤ 1)
    (hDiff : ∀ᵐ t : ℝ, HasDerivAt p (p' t) t)
    (hP'M : Measurable p') {K : ℝ} (hP'B : ∀ᵐ t : ℝ, |p' t| ≤ K) :
    let ρ := gaussianPDFReal 0 v
    let w : ℝ → ℂ := fun t ↦ ↑(ρ t*p t)
    let w' : ℝ → ℂ := fun t ↦ ↑(deriv ρ t*p t+ρ t*p' t)
    Continuous w ∧ (∀ᵐ t : ℝ, HasDerivAt w (w' t) t) ∧
      Integrable w ∧ Integrable w' ∧ Tendsto w atTop (𝓝 0) ∧ Tendsto w atBot (𝓝 0) ∧
      ∀ a b : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K w (Icc a b) := by
  intro ρ w w'
  have hρD : ∀ t, HasDerivAt ρ ((-t/(v : ℝ))*ρ t) t := hasDerivAt_centeredGaussianPDFReal v
  have hρC : Continuous ρ := continuous_iff_continuousAt.mpr fun t ↦ (hρD t).continuousAt
  have hρ₀ (t : ℝ) : 0 ≤ ρ t := gaussianPDFReal_nonneg _ _ _
  have hρI : Integrable ρ := integrable_gaussianPDFReal _ _
  have hρ' (t : ℝ) : deriv ρ t = (-t/(v : ℝ))*ρ t := (hρD t).deriv
  have hN (t : ℝ) : ‖w t‖ ≤ ρ t := by
    simp only [w,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hρ₀ t),
      abs_of_nonneg (hP t).1]
    exact mul_le_of_le_one_right (hρ₀ t) (hP t).2
  have hWC : Continuous w := Complex.continuous_ofReal.comp (hρC.mul hLip.continuous)
  have hWD : ∀ᵐ t : ℝ, HasDerivAt w (w' t) t := by
    filter_upwards [hDiff] with t ht
    simpa only [w,w',hρ'] using ((hρD t).mul ht).ofReal_comp
  have hWI : Integrable w := hρI.mono' hWC.aestronglyMeasurable (ae_of_all _ hN)
  have hDInt : Integrable (fun t : ℝ ↦ |t| * ρ t) := integrable_abs_mul_centeredGaussianPDFReal hv
  have hBase := (hDInt.const_mul ((v : ℝ)⁻¹)).add (hρI.const_mul K)
  have hWP : Measurable w' := by
    simp_rw [w',hρ']
    exact Complex.continuous_ofReal.measurable.comp
      ((((measurable_id.neg.div_const _).mul hρC.measurable).mul hLip.continuous.measurable).add
        (hρC.measurable.mul hP'M))
  have hW'I : Integrable w' := hBase.mono' hWP.aestronglyMeasurable (by
    filter_upwards [hP'B] with t ht
    have h₀ : |deriv ρ t*p t| ≤ (v : ℝ)⁻¹*(|t| * ρ t) := by
      rw [abs_mul,abs_deriv_centeredGaussianPDFReal,abs_of_nonneg (hP t).1,div_eq_mul_inv]
      have h₀ : 0 ≤ (v : ℝ)⁻¹*(|t| * ρ t) :=
        mul_nonneg (inv_nonneg.mpr v.coe_nonneg) (mul_nonneg (abs_nonneg _) (hρ₀ t))
      convert mul_le_of_le_one_right h₀ (hP t).2 using 1
      ring
    have h₁ : |ρ t*p' t| ≤ K*ρ t := by
      rw [abs_mul,abs_of_nonneg (hρ₀ t),mul_comm K]
      exact mul_le_mul_of_nonneg_left ht (hρ₀ t)
    change ‖w' t‖ ≤ _
    rw [show ‖w' t‖ = |deriv ρ t*p t+ρ t*p' t| by
      exact (Complex.norm_real _).trans (Real.norm_eq_abs _)]
    exact (abs_add_le _ _).trans (add_le_add h₀ h₁))
  have hTop := tendsto_centeredGaussianPDFReal_atTop hv
  have hBot : Tendsto ρ atBot (𝓝 0) := by
    simpa only [Function.comp_def,ρ,gaussianPDFReal_centered_neg] using
      hTop.comp tendsto_neg_atBot_atTop
  have hDecay {F : Filter ℝ} (hF : Tendsto ρ F (𝓝 0)) : Tendsto w F (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun t ↦ norm_nonneg _) hN hF)
  refine ⟨hWC,hWD,hWI,hW'I,hDecay hTop,hDecay hBot,?_⟩
  intro a b
  have hρDeriv : Continuous (deriv ρ) := by
    rw [funext hρ']
    exact (continuous_id.neg.div_const _).mul hρC
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv ρ) hρDeriv.continuousOn
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := ρ) hρC.continuousOn
  let B' : ℝ≥0 := Real.toNNReal B
  let C' : ℝ≥0 := Real.toNNReal C
  have hρLip : LipschitzOnWith B' ρ (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le
      (fun t _ ↦ (hρD t).differentiableAt)
      (fun t ht ↦ by
        change ‖deriv ρ t‖ ≤ (B' : ℝ)
        exact (hB t ht).trans (Real.le_coe_toNNReal _))
  refine ⟨B'+C'*ℓ,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hX : ‖ρ x‖ ≤ (C' : ℝ) := (hC x hx).trans (Real.le_coe_toNNReal _)
  have hY : ‖p y‖ ≤ 1 := by rw [Real.norm_of_nonneg (hP y).1]; exact (hP y).2
  have hS : ρ x*p x-ρ y*p y = ρ x*(p x-p y)+(ρ x-ρ y)*p y := by ring
  rw [dist_eq_norm,show w x-w y = (↑(ρ x*p x-ρ y*p y) : ℂ) by simp [w],Complex.norm_real,hS]
  have hx' := hLip.dist_le_mul x y
  have hy' := hρLip.dist_le_mul x hx y hy
  rw [dist_eq_norm] at hx' hy'
  calc
    _ ≤ ‖ρ x‖*‖p x-p y‖+‖ρ x-ρ y‖*‖p y‖ := by
      simpa only [norm_mul] using norm_add_le (ρ x*(p x-p y)) ((ρ x-ρ y)*p y)
    _ ≤ (C' : ℝ)*((ℓ : ℝ)*dist x y)+((B' : ℝ)*dist x y)*1 :=
      add_le_add (mul_le_mul hX hx' (norm_nonneg _) C'.coe_nonneg)
        (mul_le_mul hy' hY (norm_nonneg _) (by positivity))
    _ = _ := by push_cast; ring

/-- The derivative in the contour can be taken to be the actual
derivative of the Gaussian-weighted conditional probability. -/
theorem centeredGaussian_mul_lipschitzProbability_hasContourData
    (v : ℝ≥0) (hv : v ≠ 0) {ℓ : ℝ≥0} (p : ℝ → ℝ)
    (hLip : LipschitzWith ℓ p) (hP : ∀ t, 0 ≤ p t ∧ p t ≤ 1) :
    let a (t : ℝ) := gaussianPDFReal 0 v t*p t
    let w : ℝ → ℂ := fun t ↦ ↑(a t)
    let w' : ℝ → ℂ := fun t ↦ ↑(deriv a t)
    Continuous w ∧ (∀ᵐ t : ℝ, HasDerivAt w (w' t) t) ∧
      Integrable w ∧ Integrable w' ∧ Tendsto w atTop (𝓝 0) ∧ Tendsto w atBot (𝓝 0) ∧
      ∀ a b : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K w (Icc a b) := by
  intro a w w'
  let ρ := gaussianPDFReal 0 v
  have hAE : ∀ᵐ t : ℝ, HasDerivAt p (deriv p t) t :=
    hLip.ae_differentiableAt_real.mono fun _ ht ↦ ht.hasDerivAt
  have hB : ∀ᵐ t : ℝ, |deriv p t| ≤ (ℓ : ℝ) :=
    ae_of_all _ fun t ↦ by
      rw [← Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitz hLip
  obtain ⟨hc,hd,hi,hdi,hTop,hBot,hLoc⟩ :=
    centeredGaussian_mul_probability_contour_hypotheses v hv p (deriv p)
      hLip hP hAE (measurable_deriv _) hB
  have hEq : (fun t ↦ ((deriv ρ t*p t+ρ t*deriv p t : ℝ) : ℂ)) =ᵐ[volume] w' := by
    filter_upwards [hAE] with t ht
    exact congrArg Complex.ofReal
      (deriv_mul (hasDerivAt_centeredGaussianPDFReal v t).differentiableAt ht.differentiableAt).symm
  refine ⟨hc,?_,hi,hdi.congr hEq,hTop,hBot,hLoc⟩
  filter_upwards [hd,hEq] with t ht hEq'
  exact hEq' ▸ ht

end FixedMass
