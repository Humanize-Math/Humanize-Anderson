import FixedMass.GaussianContour
import FixedMass.GaussianContourLipschitz
import FixedMass.PhysicalInverseAnalytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian

/-!
# A weighted real boundary estimate

For a bounded holomorphic function in the upper half-plane, a vertical
shift of its average against a decaying weight is controlled by the
integral of the weight's derivative. The boundary value may be specified
almost everywhere. Cauchy's derivative estimate is used only at positive
heights, where differentiation under the integral is justified.
-/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped ComplexConjugate ContinuousMap InnerProductSpace NNReal Topology

namespace FixedMass

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev upperHalfPlane : Set ℂ := {z | 0 < z.im}

private theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_im

private def horizontalLine (t y : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * Complex.I

@[simp] private theorem horizontalLine_im (t y : ℝ) : (horizontalLine t y).im = y := by
  simp [horizontalLine, Complex.mul_im]

private theorem horizontalLine_mem (t : ℝ) {y : ℝ} (hy : 0 < y) :
    horizontalLine t y ∈ upperHalfPlane := by
  simpa only [upperHalfPlane, mem_setOf_eq, horizontalLine_im] using hy

private theorem norm_deriv_analytic_upperHalfPlane {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlane)
    (hB : ∀ z ∈ upperHalfPlane, ‖F z‖ ≤ 1) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖deriv F z‖ ≤ 2 / z.im := by
  have hz' : 0 < z.im := hz
  have hR : 0 < z.im / 2 := by positivity
  have hBall : closedBall z (z.im / 2) ⊆ upperHalfPlane := by
    intro p hp
    have hDist : ‖p - z‖ ≤ z.im / 2 := by
      simpa only [mem_closedBall, dist_eq_norm] using hp
    have hIm := (Complex.abs_im_le_norm (p - z)).trans hDist
    rw [Complex.sub_im] at hIm
    change 0 < p.im
    linarith [(abs_le.mp hIm).1]
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (F := ℂ) (C := 1) hR
    (hF.diffContOnCl_ball hBall) (fun p hp ↦ hB p (hBall (sphere_subset_closedBall hp)))
  exact hC.trans_eq (by ring)

private theorem hasDerivAt_analytic_line {F : ℂ → ℂ} {c d : ℂ} {u : ℝ}
    (h : DifferentiableAt ℂ F (c + (u : ℂ) * d)) :
    HasDerivAt (fun t : ℝ ↦ F (c + (t : ℂ) * d))
      (deriv F (c + (u : ℂ) * d) * d) u := by
  have hOfReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u :=
    Complex.ofRealCLM.hasDerivAt
  have hLine : HasDerivAt (fun t : ℝ ↦ c + (t : ℂ) * d) d u := by
    simpa only [one_mul] using (hOfReal.mul_const d).const_add c
  have hComp := (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hLine
  change HasDerivAt (fun t : ℝ ↦ F (c + (t : ℂ) * d))
    (d * deriv F (c + (u : ℂ) * d)) u at hComp
  simpa only [mul_comm d] using hComp

private theorem hasDerivAt_analytic_horizontal {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlane) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x ↦ F (horizontalLine x y)) (deriv F (horizontalLine t y)) t := by
  have hd := hF.differentiableAt (isOpen_upperHalfPlane.mem_nhds (horizontalLine_mem t hy))
  have h : DifferentiableAt ℂ F ((y : ℂ) * Complex.I + (t : ℂ) * 1) := by
    simpa only [horizontalLine, mul_one, add_comm] using hd
  simpa only [horizontalLine, mul_one, add_comm] using hasDerivAt_analytic_line h

private theorem hasDerivAt_analytic_vertical {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlane) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u ↦ F (horizontalLine t u)) (Complex.I * deriv F (horizontalLine t y)) y := by
  have hd := hF.differentiableAt (isOpen_upperHalfPlane.mem_nhds (horizontalLine_mem t hy))
  simpa only [horizontalLine, mul_comm Complex.I] using hasDerivAt_analytic_line hd

private theorem continuous_horizontal (F : ℂ → ℂ)
    (hF : ContinuousOn F upperHalfPlane) {y : ℝ} (hy : 0 < y) :
    Continuous (fun t ↦ F (horizontalLine t y)) := by
  have hLine : Continuous (fun t ↦ horizontalLine t y) := by
    unfold horizontalLine
    fun_prop
  exact continuous_iff_continuousOn_univ.mpr <|
    hF.comp hLine.continuousOn fun t _ ↦ horizontalLine_mem t hy

/-- Quantitative boundary estimate for averaging an upper-half-plane
holomorphic function against an integrable decaying weight. -/
theorem norm_weighted_verticalShift_sub_le (w w' : ℝ → ℂ) (F : ℂ → ℂ)
    (hw : Continuous w) (hw' : ∀ t, HasDerivWithinAt w (w' t) (Ioi t) t)
    (hwi : Integrable w) (hw'i : Integrable w')
    (hwTop : Tendsto w atTop (𝓝 0)) (hwBot : Tendsto w atBot (𝓝 0))
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hB : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ 1)
    (hBoundary : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      Tendsto (fun u : ℝ ↦ F ((t : ℂ) + (u : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (F (t : ℂ))))
    {y : ℝ} (hy : 0 < y) :
    ‖(∫ t, w t * F ((t : ℂ) + (y : ℂ) * Complex.I)) - ∫ t : ℝ, w t * F (t : ℂ)‖ ≤
      y * ∫ t, ‖w' t‖ := by
  let G (u t : ℝ) := w t * F (horizontalLine t u)
  let D (u t : ℝ) := w t * (Complex.I * deriv F (horizontalLine t u))
  let A (u : ℝ) := ∫ t, G u t
  let K := ∫ t, ‖w' t‖
  have hCont (u : ℝ) (hu : 0 < u) : Continuous (fun t ↦ G u t) :=
    hw.mul (continuous_horizontal F hF.continuousOn hu)
  have hDCont (u : ℝ) (hu : 0 < u) : Continuous (fun t ↦ D u t) :=
    hw.mul (continuous_const.mul
      (continuous_horizontal (deriv F) (hF.deriv isOpen_upperHalfPlane).continuousOn hu))
  have hGnorm {u : ℝ} (hu : 0 < u) (t : ℝ) : ‖G u t‖ ≤ ‖w t‖ := by
    rw [show G u t = w t * F (horizontalLine t u) from rfl, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hB _ (horizontalLine_mem t hu))
  have hDnorm {u : ℝ} (hu : 0 < u) (t : ℝ) : ‖D u t‖ ≤ ‖w t‖ * (2 / u) := by
    rw [show D u t = w t * (Complex.I * deriv F (horizontalLine t u)) from rfl,
      norm_mul, norm_mul, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [horizontalLine_im] using
      norm_deriv_analytic_upperHalfPlane hF hB (horizontalLine_mem t hu)) (norm_nonneg _)
  have hIntG (u : ℝ) (hu : 0 < u) : Integrable (G u) :=
    hwi.norm.mono' (hCont u hu).aestronglyMeasurable (ae_of_all _ (hGnorm hu))
  have hAderiv (u : ℝ) (hu : 0 < u) :
      HasDerivAt A (∫ t, D u t) u := by
    have hRadius : 0 < u / 2 := by positivity
    have hPos {v : ℝ} (hv : v ∈ ball u (u / 2)) : u / 2 < v := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hv
      linarith [hv.1]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := D) (bound := fun t ↦ ‖w t‖ * (4 / u))
      hRadius ?_ (hIntG u hu) (hDCont u hu).aestronglyMeasurable ?_
      (hwi.norm.mul_const _) ?_).2
    · filter_upwards [Ioi_mem_nhds hu] with v hv
      exact (hCont v hv).aestronglyMeasurable
    · exact ae_of_all _ fun t v hv ↦ (hDnorm (hRadius.trans (hPos hv)) t).trans
        (mul_le_mul_of_nonneg_left (by
          rw [div_le_div_iff₀ (hRadius.trans (hPos hv)) hu]
          linarith [hPos hv]) (norm_nonneg _))
    · exact ae_of_all _ fun t v hv ↦
        (hasDerivAt_analytic_vertical hF t (hRadius.trans (hPos hv))).const_mul (w t)
  have hDerivativeBound (u : ℝ) (hu : 0 < u) : ‖∫ t, D u t‖ ≤ K := by
    let f (t : ℝ) := F (horizontalLine t u)
    let f' (t : ℝ) := deriv F (horizontalLine t u)
    have hf := continuous_horizontal F hF.continuousOn hu
    have hf' := continuous_horizontal (deriv F) (hF.deriv isOpen_upperHalfPlane).continuousOn hu
    have hLeft : Integrable (fun t ↦ w' t * f t) :=
      hw'i.norm.mono' (hw'i.aestronglyMeasurable.mul hf.aestronglyMeasurable) <|
        ae_of_all _ fun t ↦ (norm_mul _ _).trans_le
          (mul_le_of_le_one_right (norm_nonneg _) (hB _ (horizontalLine_mem t hu)))
    have hRight : Integrable (fun t ↦ w t * f' t) :=
      (hwi.norm.mul_const (2 / u)).mono' (hw.mul hf').aestronglyMeasurable <|
        ae_of_all _ fun t ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (by simpa only [f', horizontalLine_im] using
            norm_deriv_analytic_upperHalfPlane hF hB (horizontalLine_mem t hu)) (norm_nonneg _)
    have hDecay {l : Filter ℝ} (h : Tendsto w l (𝓝 0)) :
        Tendsto (fun t ↦ w t * f t) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun t ↦ norm_nonneg _) (hGnorm hu)
        (by simpa only [norm_zero] using h.norm)
    have hIBP := integral_mul_rightDeriv_eq_neg hw (fun t ↦ hasDerivAt_analytic_horizontal hF t hu)
      hw' hLeft hRight (hDecay hwTop) (hDecay hwBot)
    calc
      ‖∫ t, D u t‖ = ‖Complex.I * ∫ t, w t * f' t‖ := by
        congr 1
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun t ↦ by
          change w t * (Complex.I * f' t) = Complex.I * (w t * f' t)
          ring)
      _ = ‖∫ t, w' t * f t‖ := by rw [hIBP, norm_mul, Complex.norm_I, one_mul, norm_neg]
      _ ≤ K := (norm_integral_le_integral_norm _).trans (integral_mono hLeft.norm hw'i.norm
        fun t ↦ (norm_mul _ _).trans_le
          (mul_le_of_le_one_right (norm_nonneg _) (hB _ (horizontalLine_mem t hu))))
  have hPositiveShift {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ‖A b - A a‖ ≤ K * (b - a) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu ↦ (hAderiv u (ha.trans_le hu.1)).hasDerivWithinAt)
      (fun u hu ↦ hDerivativeBound u (ha.trans_le hu.1))
      b (right_mem_Icc.mpr hab)
  have hA : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 (∫ t : ℝ, w t * F (t : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := G)
      (fun t ↦ ‖w t‖) ?_ ?_ hwi.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hCont u hu).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact ae_of_all _ (hGnorm hu)
    · filter_upwards [hBoundary] with t ht
      exact tendsto_const_nhds.mul ht
  have hL : Tendsto (fun u ↦ ‖A y - A u‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖A y - ∫ t : ℝ, w t * F (t : ℂ)‖) :=
    (tendsto_const_nhds.sub hA).norm
  have hR : Tendsto (fun u ↦ K * (y - u)) (𝓝[>] (0 : ℝ)) (𝓝 (K * y)) := by
    simpa only [sub_zero] using tendsto_const_nhds.mul
      (tendsto_const_nhds.sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))))
  have hEvent : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖A y - A u‖ ≤ K * (y - u) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy)] with u h₁ h₂
    exact hPositiveShift h₁ h₂.le
  simpa only [A, G, horizontalLine, mul_comm K y] using le_of_tendsto_of_tendsto hL hR hEvent

theorem bounded_analytic_horizontal_mul_locally_lipschitz
    (w : ℝ → ℂ) (F : ℂ → ℂ)
    (hw : ∀ a b : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K w (Icc a b))
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hB : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ 1) :
    ∀ y : ℝ, 0 < y → ∀ a b : ℝ, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun t ↦ w t * F ((t : ℂ) + (y : ℂ)*Complex.I)) (Icc a b) := by
  intro y hy a b
  obtain ⟨K,hK⟩ := hw a b
  let f (t : ℝ) := F (horizontalLine t y)
  let B : ℝ≥0 := ⟨2/y, by positivity⟩
  have hf : LipschitzWith B f := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hasDerivAt_analytic_horizontal hF t hy).differentiableAt)
    intro t
    rw [(hasDerivAt_analytic_horizontal hF t hy).deriv]
    change ‖deriv F (horizontalLine t y)‖ ≤ 2/y
    simpa only [horizontalLine_im] using
      norm_deriv_analytic_upperHalfPlane hF hB (horizontalLine_mem t hy)
  let M : ℝ≥0 := ‖w a‖₊ + K*‖b-a‖₊
  refine ⟨K+M*B,LipschitzOnWith.of_dist_le_mul fun x hx z hz ↦ ?_⟩
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hzu : dist z a ≤ ‖b-a‖ := by
    rw [Real.dist_eq,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz.1),
      abs_of_nonneg (sub_nonneg.mpr (hx.1.trans hx.2))]
    exact sub_le_sub_right hz.2 _
  have hMass : ‖w z‖ ≤ (M : ℝ) := by
    have h := (hK.dist_le_mul z hz a ha).trans (mul_le_mul_of_nonneg_left hzu K.coe_nonneg)
    rw [dist_eq_norm] at h
    calc
      ‖w z‖ ≤ ‖w z-w a‖+‖w a‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w z-w a) (w a)
      _ ≤ _ := by
        change ‖w z-w a‖+‖w a‖ ≤ ‖w a‖+(K : ℝ)*‖b-a‖
        linarith only [h]
  have hPoint : ‖f x‖ ≤ 1 := hB _ (horizontalLine_mem x hy)
  have hDiff : ‖w x-w z‖ ≤ (K : ℝ)*dist x z := by
    simpa only [dist_eq_norm] using hK.dist_le_mul x hx z hz
  have hDiff' : ‖f x-f z‖ ≤ (B : ℝ)*dist x z := by
    have h := hf.dist_le_mul x z
    rwa [dist_eq_norm] at h
  change dist (w x*f x) (w z*f z) ≤ ((K+M*B : ℝ≥0) : ℝ)*dist x z
  rw [dist_eq_norm,show w x*f x-w z*f z = (w x-w z)*f x+w z*(f x-f z) by ring]
  calc
    _ ≤ ‖(w x-w z)*f x‖+‖w z*(f x-f z)‖ := norm_add_le _ _
    _ ≤ ((K : ℝ)*dist x z)*1+(M : ℝ)*((B : ℝ)*dist x z) := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hDiff hPoint (norm_nonneg _) (by positivity))
        (mul_le_mul hMass hDiff' (norm_nonneg _) M.coe_nonneg)
    _ = _ := by push_cast; ring

set_option maxHeartbeats 1300000 in
theorem gaussian_vertical_weight_identity_of_bounded_analytic
    (w w' : ℝ → ℂ) (F : ℂ → ℂ)
    (hw : Continuous w) (hw' : ∀ᵐ t : ℝ, HasDerivAt w (w' t) t)
    (hwi : Integrable w) (hw'i : Integrable w')
    (hwTop : Tendsto w atTop (𝓝 0)) (hwBot : Tendsto w atBot (𝓝 0))
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hB : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ 1)
    (hLip : ∀ y : ℝ, 0 < y → ∀ a b : ℝ, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun t ↦ w t * F ((t : ℂ) + (y : ℂ)*Complex.I)) (Icc a b))
    (hBoundary : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      Tendsto (fun u : ℝ ↦ F ((t : ℂ) + (u : ℂ)*Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (F (t : ℂ)))) :
    (∫ t, w t * F (t : ℂ)) = (∫ t, w t * F ((t : ℂ) + Complex.I)) +
      Complex.I * ∫ y in Ioc (0 : ℝ) 1, ∫ t, w' t * F ((t : ℂ) + (y : ℂ)*Complex.I) := by
  let G (u t : ℝ) := w t * F (horizontalLine t u)
  let D (u t : ℝ) := w t * (Complex.I * deriv F (horizontalLine t u))
  let A (u : ℝ) := ∫ t, G u t
  let Q (u : ℝ) := ∫ t, w' t * F (horizontalLine t u)
  let K := ∫ t, ‖w' t‖
  have hCont (u : ℝ) (hu : 0 < u) : Continuous (G u) :=
    hw.mul (continuous_horizontal F hF.continuousOn hu)
  have hDCont (u : ℝ) (hu : 0 < u) : Continuous (D u) :=
    hw.mul (continuous_const.mul
      (continuous_horizontal (deriv F) (hF.deriv isOpen_upperHalfPlane).continuousOn hu))
  have hGnorm {u : ℝ} (hu : 0 < u) (t : ℝ) : ‖G u t‖ ≤ ‖w t‖ := by
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hB _ (horizontalLine_mem t hu))
  have hDnorm {u : ℝ} (hu : 0 < u) (t : ℝ) : ‖D u t‖ ≤ ‖w t‖ * (2/u) := by
    dsimp only [D]
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [horizontalLine_im] using
      norm_deriv_analytic_upperHalfPlane hF hB (horizontalLine_mem t hu)) (norm_nonneg _)
  have hDiff (u : ℝ) (hu : 0 < u) : HasDerivAt A (∫ t, D u t) u := by
    have hRadius : 0 < u/2 := half_pos hu
    have hPos {v : ℝ} (hv : v ∈ ball u (u/2)) : u/2 < v := by
      rw [mem_ball,Real.dist_eq,abs_lt] at hv
      linarith [hv.1]
    have hInt : Integrable (G u) := hwi.norm.mono' (hCont u hu).aestronglyMeasurable
      (ae_of_all _ (hGnorm hu))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := D) (bound := fun t ↦ ‖w t‖*(4/u)) hRadius ?_ hInt
      (hDCont u hu).aestronglyMeasurable ?_ (hwi.norm.mul_const _) ?_).2
    · filter_upwards [Ioi_mem_nhds hu] with v hv
      exact (hCont v hv).aestronglyMeasurable
    · exact ae_of_all _ fun t v hv ↦ (hDnorm (hRadius.trans (hPos hv)) t).trans
        (mul_le_mul_of_nonneg_left (by
          rw [div_le_div_iff₀ (hRadius.trans (hPos hv)) hu]
          linarith [hPos hv]) (norm_nonneg _))
    · exact ae_of_all _ fun t v hv ↦
        (hasDerivAt_analytic_vertical hF t (hRadius.trans (hPos hv))).const_mul (w t)
  have hDeriv (u : ℝ) (hu : 0 < u) : HasDerivAt A (-Complex.I * Q u) u := by
    let f (t : ℝ) := F (horizontalLine t u)
    let f' (t : ℝ) := deriv F (horizontalLine t u)
    have hf := continuous_horizontal F hF.continuousOn hu
    have hf' := continuous_horizontal (deriv F) (hF.deriv isOpen_upperHalfPlane).continuousOn hu
    have hLeft : Integrable (fun t ↦ w' t * f t) :=
      hw'i.norm.mono' (hw'i.aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (ae_of_all _ fun t ↦ (norm_mul _ _).trans_le
          (mul_le_of_le_one_right (norm_nonneg _) (hB _ (horizontalLine_mem t hu))))
    have hRight : Integrable (fun t ↦ w t * f' t) :=
      (hwi.norm.mul_const (2/u)).mono' (hw.mul hf').aestronglyMeasurable
        (ae_of_all _ fun t ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (by simpa only [f',horizontalLine_im] using
            norm_deriv_analytic_upperHalfPlane hF hB (horizontalLine_mem t hu)) (norm_nonneg _))
    have hDecay {l : Filter ℝ} (h : Tendsto w l (𝓝 0)) :
        Tendsto (fun t ↦ w t * f t) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun t ↦ norm_nonneg _) (hGnorm hu) (by simpa only [norm_zero] using h.norm)
    have hIBP := integral_mul_aeDeriv_eq_neg hw (fun t ↦ hasDerivAt_analytic_horizontal hF t hu)
      hw' (hLip u hu) hLeft hRight (hDecay hwTop) (hDecay hwBot)
    have h := hDiff u hu
    have hEq : (∫ t, D u t) = Complex.I * ∫ t, w t * f' t := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by
        change w t*(Complex.I*f' t) = Complex.I*(w t*f' t)
        ring)
    rw [hEq,hIBP,mul_neg,← neg_mul] at h
    exact h
  have hA₀ : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 (∫ t : ℝ, w t * F (t : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := G) (fun t ↦ ‖w t‖) ?_ ?_ hwi.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hCont u hu).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact ae_of_all _ (hGnorm hu)
    · filter_upwards [hBoundary] with t ht
      exact tendsto_const_nhds.mul ht
  have hQnorm (u : ℝ) (hu : 0 < u) : ‖Q u‖ ≤ K :=
    norm_integral_le_of_norm_le hw'i.norm <| ae_of_all _ fun t ↦ (norm_mul _ _).trans_le
      (mul_le_of_le_one_right (norm_nonneg _) (hB _ (horizontalLine_mem t hu)))
  have hQcont (u : ℝ) (hu : 0 < u) : ContinuousAt Q u := by
    refine tendsto_integral_filter_of_dominated_convergence (F := fun u t ↦ w' t * F (horizontalLine t u))
      (fun t ↦ ‖w' t‖) ?_ ?_ hw'i.norm ?_
    · filter_upwards [Ioi_mem_nhds hu] with v hv
      exact hw'i.aestronglyMeasurable.mul (continuous_horizontal F hF.continuousOn hv).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds hu] with v hv
      exact ae_of_all _ fun t ↦ (norm_mul _ _).trans_le
        (mul_le_of_le_one_right (norm_nonneg _) (hB _ (horizontalLine_mem t hv)))
    · exact ae_of_all _ fun t ↦ tendsto_const_nhds.mul
        (hasDerivAt_analytic_vertical hF t hu).continuousAt
  have hIQ : IntervalIntegrable Q volume (0 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hQc : ContinuousOn Q (Ioc (0 : ℝ) 1) := fun y hy ↦ (hQcont y hy.1).continuousWithinAt
    exact (integrable_const K).mono' (hQc.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hQnorm u hu.1)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun u hu ↦ hDeriv u hu.1) (hIQ.const_mul (-Complex.I)) hA₀
    ((hDeriv 1 zero_lt_one).continuousAt.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one] at hFTC
  have hFin : (∫ t, w t * F (t : ℂ)) = A 1 + Complex.I * ∫ y in Ioc (0 : ℝ) 1, Q y := by
    linear_combination hFTC
  simpa only [A,G,Q,horizontalLine,Complex.ofReal_one,one_mul] using hFin

private abbrev normalDensity : ℝ → ℝ := gaussianPDFReal 0 1

private theorem normalDensity_eq (t : ℝ) :
    normalDensity t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * t ^ 2) := by
  simp only [normalDensity, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private theorem hasDerivAt_normalDensity (t : ℝ) :
    HasDerivAt normalDensity (-t * normalDensity t) t := by
  have h := ((((hasDerivAt_id t).pow 2).const_mul (-(1 / 2 : ℝ))).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  rw [show normalDensity = (fun t ↦
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * t ^ 2)) from funext normalDensity_eq]
  convert h using 1
  norm_num only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
  ring

private theorem integrable_abs_mul_normalDensity : Integrable (fun t ↦ |t| * normalDensity t) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).norm
  refine (h.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr ?_
  refine ae_of_all _ fun t ↦ ?_
  change (Real.sqrt (2 * Real.pi))⁻¹ * ‖t * Real.exp (-(1 / 2) * t ^ 2)‖ =
    |t| * normalDensity t
  rw [normalDensity_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  ring

private theorem normalDensity_tendsto_atTop : Tendsto normalDensity atTop (𝓝 0) := by
  have hPow : Tendsto (fun t : ℝ ↦ t ^ (2 : ℕ)) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hExp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2) * t ^ 2)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (hPow.atTop_mul_const_of_neg (show (-(1 / 2 : ℝ)) < 0 by norm_num))
    change Tendsto (fun t : ℝ ↦ Real.exp (t ^ 2 * -(1 / 2))) atTop (𝓝 0) at h
    exact h.congr (fun t ↦ congrArg Real.exp (mul_comm _ _))
  rw [show normalDensity = (fun t ↦
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * t ^ 2)) from funext normalDensity_eq]
  simpa only [mul_zero] using tendsto_const_nhds.mul hExp

private theorem normalDensity_tendsto_atBot : Tendsto normalDensity atBot (𝓝 0) := by
  have h := normalDensity_tendsto_atTop.comp tendsto_neg_atBot_atTop
  change Tendsto (fun t ↦ normalDensity (-t)) atBot (𝓝 0) at h
  have hEven (t : ℝ) : normalDensity (-t) = normalDensity t := by
    simp only [normalDensity_eq, neg_sq]
  simpa only [Function.comp_apply, hEven] using h

theorem norm_standardGaussian_density_le_normalizer (t : ℝ) :
    ‖gaussianPDFReal 0 1 t‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  change ‖normalDensity t‖ ≤ _
  rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
  change normalDensity t ≤ _
  rw [normalDensity_eq]
  have hExp : Real.exp (-(1 / 2) * t ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  exact mul_le_of_le_one_right (by positivity) hExp

theorem lipschitzWith_standardGaussian_density :
    LipschitzWith ⟨(Real.sqrt (2 * Real.pi))⁻¹, by positivity⟩ (gaussianPDFReal 0 1) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hasDerivAt_normalDensity t).differentiableAt)
  intro t
  rw [(hasDerivAt_normalDensity t).deriv]
  change ‖-t * normalDensity t‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹
  rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
  change |t| * normalDensity t ≤ _
  rw [normalDensity_eq, mul_left_comm]
  have h₁ : |t| ≤ 1 + (1 / 2 : ℝ) * t ^ 2 := by
    have h := sq_nonneg (|t| - 1)
    rw [sub_sq, sq_abs] at h
    nlinarith only [h]
  have h₂ : |t| ≤ Real.exp ((1 / 2 : ℝ) * t ^ 2) := by
    have h := Real.add_one_le_exp ((1 / 2 : ℝ) * t ^ 2)
    linarith only [h₁, h]
  have h₃ : |t| * Real.exp (-(1 / 2) * t ^ 2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, show (1 / 2 : ℝ) * t ^ 2 + -(1 / 2) * t ^ 2 = 0 by ring, Real.exp_zero]
  exact mul_le_of_le_one_right (by positivity) h₃

/-- Real Gaussian integration by parts for the locally Lipschitz
decision-weighted observable used in the mixed covariance computation. -/
theorem gaussianReal_integral_mul_eq_ae_derivative {F F' : ℝ → ℝ}
    (hF : Continuous F) (hDeriv : ∀ᵐ t : ℝ, HasDerivAt F (F' t) t)
    {B : ℝ} (hBound : ∀ t, ‖F t‖ ≤ B)
    (hLip : ∀ a b : ℝ, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun t ↦ gaussianPDFReal 0 1 t * F t) (Icc a b))
    (hInt : Integrable (fun t ↦ gaussianPDFReal 0 1 t * F' t)) :
    (∫ t, t * F t ∂gaussianReal 0 1) = ∫ t, F' t ∂gaussianReal 0 1 := by
  let d := normalDensity
  let H (t : ℝ) := d t * F t
  let L (t : ℝ) := d t * (t * F t)
  let R (t : ℝ) := d t * F' t
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_normalDensity t).continuousAt
  have hH : Continuous H := hd.mul hF
  have hL : Integrable L := (integrable_abs_mul_normalDensity.const_mul B).mono'
    (hd.mul (continuous_id.mul hF)).aestronglyMeasurable (ae_of_all _ fun t ↦ by
      change ‖d t * (t * F t)‖ ≤ B * (|t| * d t)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t), Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBound t) (abs_nonneg _))
        (gaussianPDFReal_nonneg 0 1 t)).trans_eq (by ring))
  have hR : Integrable R := hInt
  have hH' : ∀ᵐ t : ℝ, HasDerivAt H (R t - L t) t := hDeriv.mono fun t ht ↦ by
    have h := (hasDerivAt_normalDensity t).mul ht
    convert h using 1
    dsimp only [d, R, L]
    ring
  have hEnd {l : Filter ℝ} (hd₀ : Tendsto d l (𝓝 0)) : Tendsto H l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hDb := hd₀.mul_const B
    simp only [zero_mul] at hDb
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hDb
    exact Eventually.of_forall fun t ↦ by
      change ‖d t * F t‖ ≤ d t * B
      rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
      exact mul_le_mul_of_nonneg_left (hBound t) (gaussianPDFReal_nonneg 0 1 t)
  have hEq : ∀ᶠ u in atTop, (∫ t in -u..u, R t - L t) = H u - H (-u) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    obtain ⟨K, hK⟩ := hLip (-u - 1) (u + 1)
    exact interval_integral_eq_sub_of_ae_deriv_lipschitz (by linarith) hH hK hH'
  have hT := intervalIntegral_tendsto_integral (hR.sub hL) tendsto_neg_atTop_atBot tendsto_id
  have hT₀ : Tendsto (fun u ↦ ∫ t in -u..u, R t - L t) atTop (𝓝 0) := by
    have h := (hEnd normalDensity_tendsto_atTop).sub
      ((hEnd normalDensity_tendsto_atBot).comp tendsto_neg_atTop_atBot)
    rw [sub_zero] at h
    exact h.congr' (hEq.mono fun _ he ↦ he.symm)
  have hZero := tendsto_nhds_unique hT hT₀
  change (∫ t, R t - L t) = 0 at hZero
  rw [integral_sub hR hL] at hZero
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact (sub_eq_zero.mp hZero).symm

private theorem integrable_standardGaussian_iff_density_mul {F : ℝ → ℝ} :
    Integrable F (gaussianReal 0 1) ↔ Integrable (fun t ↦ normalDensity t * F t) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun t ↦ gaussianPDF_lt_top)]
  simp only [normalDensity, toReal_gaussianPDF, smul_eq_mul]

/-- Sum the Gaussian integration-by-parts identity over the finite
conditional activation choices. The two derivative terms retain their
literal roles as observable and probability derivatives. -/
theorem gaussianReal_integral_mul_finset_weighted_choices {J : Type*} (s : Finset J)
    (w w' F F' : J → ℝ → ℝ)
    (hCont : ∀ j ∈ s, Continuous (fun t ↦ w j t * F j t))
    (hDeriv : ∀ j ∈ s, ∀ᵐ t : ℝ,
      HasDerivAt (fun t ↦ w j t * F j t) (w j t * F' j t + w' j t * F j t) t)
    (B : J → ℝ)
    (hBound : ∀ j ∈ s, ∀ t, ‖w j t * F j t‖ ≤ B j)
    (hLip : ∀ j ∈ s, ∀ a b : ℝ, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun t ↦ gaussianPDFReal 0 1 t * (w j t * F j t)) (Icc a b))
    (hI₁ : ∀ j ∈ s, Integrable (fun t ↦ w j t * F' j t) (gaussianReal 0 1))
    (hI₂ : ∀ j ∈ s, Integrable (fun t ↦ w' j t * F j t) (gaussianReal 0 1)) :
    (∫ t, t * ∑ j ∈ s, w j t * F j t ∂gaussianReal 0 1) =
      (∫ t, ∑ j ∈ s, w j t * F' j t ∂gaussianReal 0 1) +
        ∫ t, ∑ j ∈ s, w' j t * F j t ∂gaussianReal 0 1 := by
  have hL (j : J) (hj : j ∈ s) : Integrable (fun t ↦ t * (w j t * F j t)) (gaussianReal 0 1) := by
    rw [integrable_standardGaussian_iff_density_mul]
    have hd : Continuous normalDensity := continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_normalDensity t).continuousAt
    exact (integrable_abs_mul_normalDensity.const_mul (B j)).mono'
      (hd.mul (continuous_id.mul (hCont j hj))).aestronglyMeasurable (ae_of_all _ fun t ↦ by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t), Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBound j hj t) (abs_nonneg _))
          (gaussianPDFReal_nonneg 0 1 t)).trans_eq (by ring))
  have hEq (j : J) (hj : j ∈ s) :
      (∫ t, t * (w j t * F j t) ∂gaussianReal 0 1) =
        (∫ t, w j t * F' j t ∂gaussianReal 0 1) + ∫ t, w' j t * F j t ∂gaussianReal 0 1 := by
    have hI : Integrable (fun t ↦ gaussianPDFReal 0 1 t * (w j t * F' j t + w' j t * F j t)) :=
      integrable_standardGaussian_iff_density_mul.mp ((hI₁ j hj).add (hI₂ j hj))
    rw [gaussianReal_integral_mul_eq_ae_derivative (hCont j hj) (hDeriv j hj)
      (hBound j hj) (hLip j hj) hI, integral_add (hI₁ j hj) (hI₂ j hj)]
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum s hL, integral_finset_sum s hI₁, integral_finset_sum s hI₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hEq

private def gaussianBoundaryWeight (a t : ℝ) : ℂ :=
  (normalDensity t : ℂ) * Complex.exp (((a * t : ℝ) : ℂ) * Complex.I)

private def gaussianBoundaryWeightDeriv (a t : ℝ) : ℂ :=
  ((-t : ℝ) + (a : ℂ) * Complex.I) * gaussianBoundaryWeight a t

private theorem norm_gaussianBoundaryWeight (a t : ℝ) :
    ‖gaussianBoundaryWeight a t‖ = normalDensity t := by
  rw [gaussianBoundaryWeight, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]

private theorem hasDerivAt_gaussianBoundaryWeight (a t : ℝ) :
    HasDerivAt (gaussianBoundaryWeight a) (gaussianBoundaryWeightDeriv a t) t := by
  have hRe : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hArg : HasDerivAt (fun r : ℝ ↦ ((a * r : ℝ) : ℂ) * Complex.I) ((a : ℂ) * Complex.I) t := by
    simpa only [Complex.ofReal_mul, mul_one] using (hRe.const_mul (a : ℂ)).mul_const Complex.I
  have hNorm := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_normalDensity t)
  change HasDerivAt (fun t : ℝ ↦ (normalDensity t : ℂ)) ((-t * normalDensity t : ℝ) : ℂ)
    t at hNorm
  have h := hNorm.mul hArg.cexp
  convert h using 1
  simp only [gaussianBoundaryWeightDeriv, gaussianBoundaryWeight, Complex.ofReal_mul,
    Complex.ofReal_neg]
  ring

private theorem norm_gaussianBoundaryWeightDeriv_le (a t : ℝ) :
    ‖gaussianBoundaryWeightDeriv a t‖ ≤ (|t| + |a|) * normalDensity t := by
  rw [gaussianBoundaryWeightDeriv, norm_mul, norm_gaussianBoundaryWeight]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans_eq ?_)
    (gaussianPDFReal_nonneg 0 1 t)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_neg]

private theorem integrable_gaussianBoundaryWeight (a : ℝ) : Integrable (gaussianBoundaryWeight a) := by
  have hc : Continuous (gaussianBoundaryWeight a) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_gaussianBoundaryWeight a t).continuousAt
  exact (integrable_gaussianPDFReal 0 1).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun t ↦ (norm_gaussianBoundaryWeight a t).le)

private theorem integrable_gaussianBoundaryWeightDeriv (a : ℝ) :
    Integrable (gaussianBoundaryWeightDeriv a) := by
  have hc : Continuous (gaussianBoundaryWeight a) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_gaussianBoundaryWeight a t).continuousAt
  have hd : Continuous (gaussianBoundaryWeightDeriv a) :=
    ((Complex.continuous_ofReal.comp continuous_neg).add continuous_const).mul hc
  have hInt : Integrable (fun t ↦ (|t| + |a|) * normalDensity t) := by
    simpa only [add_mul] using integrable_abs_mul_normalDensity.add
      ((integrable_gaussianPDFReal 0 1).const_mul |a|)
  exact hInt.mono' hd.aestronglyMeasurable (ae_of_all _ (norm_gaussianBoundaryWeightDeriv_le a))

private theorem gaussianBoundaryWeight_decay {a : ℝ} {l : Filter ℝ}
    (h : Tendsto normalDensity l (𝓝 0)) : Tendsto (gaussianBoundaryWeight a) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_gaussianBoundaryWeight]
  exact h

/-- First absolute moment of a standard real Gaussian, written as the
Lebesgue integral of its normalized density. -/
def boundaryGaussianFirstAbs : ℝ := ∫ t : ℝ, |t| * normalDensity t

private theorem integral_norm_gaussianBoundaryWeightDeriv_le (a : ℝ) :
    (∫ t, ‖gaussianBoundaryWeightDeriv a t‖) ≤ boundaryGaussianFirstAbs + |a| := by
  calc
    _ ≤ ∫ t : ℝ, |t| * normalDensity t + |a| * normalDensity t :=
      integral_mono (integrable_gaussianBoundaryWeightDeriv a).norm
        (integrable_abs_mul_normalDensity.add ((integrable_gaussianPDFReal 0 1).const_mul |a|))
        (fun t ↦ (norm_gaussianBoundaryWeightDeriv_le a t).trans_eq (add_mul _ _ _))
    _ = _ := by
      rw [integral_add integrable_abs_mul_normalDensity ((integrable_gaussianPDFReal 0 1).const_mul |a|),
        integral_const_mul, integral_gaussianPDFReal_eq_one _ (by norm_num : (1 : ℝ≥0) ≠ 0), mul_one]
      rfl

/-- The boundary estimate under the standard Gaussian law, also with a
linear phase on the original real Gaussian coordinate. -/
theorem norm_gaussian_verticalShift_sub_le (F : ℂ → ℂ) (a : ℝ)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hB : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ 1)
    (hBoundary : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      Tendsto (fun u : ℝ ↦ F ((t : ℂ) + (u : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (F (t : ℂ))))
    {y : ℝ} (hy : 0 < y) :
    ‖(∫ t, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
        F ((t : ℂ) + (y : ℂ) * Complex.I) ∂gaussianReal 0 1) -
        ∫ t, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * F (t : ℂ) ∂gaussianReal 0 1‖ ≤
      y * (boundaryGaussianFirstAbs + |a|) := by
  have hc : Continuous (gaussianBoundaryWeight a) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_gaussianBoundaryWeight a t).continuousAt
  have h := norm_weighted_verticalShift_sub_le (gaussianBoundaryWeight a)
    (gaussianBoundaryWeightDeriv a) F hc
    (fun t ↦ (hasDerivAt_gaussianBoundaryWeight a t).hasDerivWithinAt)
    (integrable_gaussianBoundaryWeight a) (integrable_gaussianBoundaryWeightDeriv a)
    (gaussianBoundaryWeight_decay normalDensity_tendsto_atTop)
    (gaussianBoundaryWeight_decay normalDensity_tendsto_atBot) hF hB hBoundary hy
  simp_rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    Complex.real_smul, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (integral_norm_gaussianBoundaryWeightDeriv_le a) hy.le)

/-- Conditioned on a real residual potential, the quadratic phase of the
physical operator obeys the Gaussian boundary bound. The shift height in
the normalized constant coordinate is σ/g for a resolvent shift σ. -/
theorem norm_fixedMassConstantModePhase_gaussian_verticalShift_sub_le
    {I : Type*} (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2) (hw : ∀ i ∈ s, 0 ≤ w i)
    (p : C(UnitTorus, ℂ) × ℝ) (hReal : ∀ x, conj (p.1 x) = p.1 x)
    (hg : 0 < coupling strength ε) (a : ℝ) {y : ℝ} (hy : 0 < y) :
    let F := fixedMassConstantModePhase m hm strength ε counterterm s w f p
    ‖(∫ t, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
        F ((t : ℂ) + (y : ℂ) * Complex.I) ∂gaussianReal 0 1) -
        ∫ t, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * F (t : ℂ) ∂gaussianReal 0 1‖ ≤
      y * (boundaryGaussianFirstAbs + |a|) := by
  dsimp only
  refine norm_gaussian_verticalShift_sub_le _ a
    (differentiableOn_fixedMassConstantModePhase m hm strength ε counterterm s w f p hReal hg)
    ?_ ?_ hy
  · intro z hz
    refine norm_fixedMassResolventPhase_le_one m hm strength ε counterterm _ hg ?_ s w f hw p hReal
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      mul_pos hg hz
  · have hPoles := fixedMassConstantPoles_countable m hm strength ε counterterm p.1 hReal hg.ne'
    have hGood : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), IsUnit
        (fixedMassFactor m hm strength ε counterterm (p.1 + ContinuousMap.const UnitTorus (t : ℂ))) :=
      ae_iff.mpr (hPoles.measure_zero _)
    filter_upwards [hGood] with t ht
    have hC := continuousAt_fixedMassConstantModePhase_real m hm strength ε counterterm t s w f p ht
    have hL : Continuous (fun u : ℝ ↦ (t : ℂ) + (u : ℂ) * Complex.I) := by fun_prop
    have hL0 : Tendsto (fun u : ℝ ↦ (t : ℂ) + (u : ℂ) * Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝 (t : ℂ)) := by
      simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
        (hL.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hC.tendsto.comp hL0

private theorem fixedMassShiftedInverseVersion_add_real_coordinate
    (m : ℝ) (hm : 0 < m) (strength ε counterterm t : ℝ)
    {z : ℂ} (hz : z.im ≠ 0) (U : C(UnitTorus, ℂ))
    (hU : ∀ x, conj (U x) = U x) :
    fixedMassShiftedInverseVersion m hm strength ε counterterm
        (((coupling strength ε : ℝ) : ℂ) * (t : ℂ) + z) U =
      fixedMassShiftedInverseVersion m hm strength ε counterterm z
        (U + ContinuousMap.const UnitTorus (t : ℂ)) := by
  have hIm : ((((coupling strength ε : ℝ) : ℂ) * (t : ℂ)) + z).im ≠ 0 := by
    simpa [Complex.add_im, Complex.mul_im] using hz
  have hReal : ∀ x, conj ((U + ContinuousMap.const UnitTorus (t : ℂ)) x) =
      (U + ContinuousMap.const UnitTorus (t : ℂ)) x := by
    intro x
    simp [ContinuousMap.add_apply, ContinuousMap.const_apply, hU]
  have h₁ := fixedMassShiftedInverseVersion_isDomainInverse m hm strength ε counterterm
    _ hIm U hU
  have h₂ := fixedMassShiftedInverseVersion_isDomainInverse m hm strength ε counterterm
    z hz _ hReal
  have hOp : fixedMassShiftedOperator m strength ε counterterm
        (((coupling strength ε : ℝ) : ℂ) * (t : ℂ) + z) U =
      fixedMassShiftedOperator m strength ε counterterm z
        (U + ContinuousMap.const UnitTorus (t : ℂ)) := by
    simp only [fixedMassShiftedOperator, fixedMassOperator_add_constant_mode, Complex.ofReal_mul,
      add_smul]
    abel
  rw [hOp] at h₁
  exact h₁.unique h₂

/-- In the actual resolvent, translating the real constant noise coordinate
leaves the imaginary spectral shift equal to σ. The comparison is between
the original real resolvent phase and the original nonreal resolvent
phase, both with the same noise realization and mixed linear phase. -/
theorem norm_originalResolvent_gaussian_boundary_le
    {I : Type*} (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2) (hw : ∀ i ∈ s, 0 ≤ w i)
    (p : C(UnitTorus, ℂ) × ℝ) (hReal : ∀ x, conj (p.1 x) = p.1 x)
    (hg : 0 < coupling strength ε) (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let g := coupling strength ε
    let G (z : ℂ) (t : ℝ) := Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
      fixedMassResolventPhase m hm strength ε counterterm z g s w f
        (p.1 + ContinuousMap.const UnitTorus (t : ℂ), p.2)
    ‖(∫ t, G ((σ : ℂ) * Complex.I) t ∂gaussianReal 0 1) -
        ∫ t, G 0 t ∂gaussianReal 0 1‖ ≤ (σ / g) * (boundaryGaussianFirstAbs + |a|) := by
  let g := coupling strength ε
  let F := fixedMassConstantModePhase m hm strength ε counterterm s w f p
  let z : ℂ := (σ : ℂ) * Complex.I
  let y := σ / g
  have hy : 0 < y := div_pos hσ hg
  have hz : z.im ≠ 0 := by simpa [z, Complex.mul_im] using hσ.ne'
  have h₁ (t : ℝ) : F ((t : ℂ) + (y : ℂ) * Complex.I) =
      fixedMassResolventPhase m hm strength ε counterterm z g s w f
        (p.1 + ContinuousMap.const UnitTorus (t : ℂ), p.2) := by
    have hgy : g * y = σ := by
      dsimp only [y]
      exact mul_div_cancel₀ _ hg.ne'
    have hArg : ((g : ℝ) : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) =
        ((g : ℝ) : ℂ) * (t : ℂ) + z := by
      rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul g y, hgy]
    have hInv : fixedMassShiftedInverseVersion m hm strength ε counterterm
          (((g : ℝ) : ℂ) * (t : ℂ) + z) p.1 =
        fixedMassShiftedInverseVersion m hm strength ε counterterm z
          (p.1 + ContinuousMap.const UnitTorus (t : ℂ)) :=
      fixedMassShiftedInverseVersion_add_real_coordinate m hm strength ε counterterm t hz p.1 hReal
    simp only [F, fixedMassConstantModePhase, fixedMassResolventPhase, ← show g = coupling strength ε from rfl,
      hArg, hInv]
  have h₀ (t : ℝ) : F (t : ℂ) =
      fixedMassResolventPhase m hm strength ε counterterm 0 g s w f
        (p.1 + ContinuousMap.const UnitTorus (t : ℂ), p.2) := by
    simp only [F, fixedMassConstantModePhase, fixedMassResolventPhase, g,
      fixedMassShiftedInverseVersion_mul_constant, fixedMassShiftedInverseVersion_zero]
  have h := norm_fixedMassConstantModePhase_gaussian_verticalShift_sub_le m hm strength ε
    counterterm s w f hw p hReal hg a hy
  change ‖(∫ t, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
        F ((t : ℂ) + (y : ℂ) * Complex.I) ∂gaussianReal 0 1) -
        ∫ t, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * F (t : ℂ) ∂gaussianReal 0 1‖ ≤
      y * (boundaryGaussianFirstAbs + |a|) at h
  simp_rw [h₁, h₀] at h
  exact h

theorem fixedMassRealInverse_inner_im_zero
    (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ) (U : C(UnitTorus, ℂ))
    (hU : ∀ x, conj (U x) = U x) (f : UnitTorusL2) :
    (⟪f, fixedMassInverseVersion m hm strength ε counterterm U f⟫_ℂ).im = 0 := by
  by_cases hu : IsUnit (fixedMassFactor m hm strength ε counterterm U)
  · have hR := fixedMassInverseVersion_isDomainInverse m hm strength ε counterterm U hu
    let g : UnitTorusDomain := ⟨_, hR.inDomain f⟩
    have hSym := fixedMassOperator_inner_symmetric m strength ε counterterm U hU g g
    have hg : fixedMassOperator m strength ε counterterm U g = f := hR.apply_inverse f
    rw [hg] at hSym
    exact Complex.conj_eq_iff_im.mp
      ((inner_conj_symm (𝕜 := ℂ) (g : UnitTorusL2) f).trans hSym.symm)
  · simp [fixedMassInverseVersion, Ring.inverse_non_unit _ hu, inner_zero_right]

private theorem norm_fixedMassResolventPhase_zero
    {I : Type*} (m : ℝ) (hm : 0 < m) (strength ε counterterm g : ℝ)
    (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2)
    (p : C(UnitTorus, ℂ) × ℝ) (hReal : ∀ x, conj (p.1 x) = p.1 x) :
    ‖fixedMassResolventPhase m hm strength ε counterterm 0 g s w f p‖ = 1 := by
  have hSum :
      (∑ i ∈ s, (w i : ℂ) *
        ⟪f i, fixedMassShiftedInverseVersion m hm strength ε counterterm 0 p.1 (f i)⟫_ℂ).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp [Complex.mul_im, fixedMassShiftedInverseVersion_zero,
        fixedMassRealInverse_inner_im_zero m hm strength ε counterterm p.1 hReal (f i)]
  unfold fixedMassResolventPhase
  rw [Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.mul_re (p.2 : ℂ), Complex.I_re,
    Complex.I_im, mul_zero, mul_zero, mul_one, mul_one, Complex.ofReal_im, sub_self, add_zero,
    zero_sub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hSum,
    mul_zero, neg_zero, Real.exp_zero]

/-- Average the original boundary comparison over an independent arbitrary
law of the real residual potential and real residual phase. The Gaussian
weight carries the linear phase coefficient of the removed constant mode. -/
theorem norm_originalResolvent_boundary_prod_le {I : Type*}
    (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ν : ProbabilityMeasure (C(UnitTorus, ℂ) × ℝ))
    (hReal : ∀ᵐ p ∂(ν : Measure (C(UnitTorus, ℂ) × ℝ)), ∀ x, conj (p.1 x) = p.1 x)
    (hg : 0 < coupling strength ε) (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let g := coupling strength ε
    let G (z : ℂ) (p : (C(UnitTorus, ℂ) × ℝ) × ℝ) :=
      Complex.exp (((a * p.2 : ℝ) : ℂ) * Complex.I) *
        fixedMassResolventPhase m hm strength ε counterterm z g s w f
          (p.1.1 + ContinuousMap.const UnitTorus (p.2 : ℂ), p.1.2)
    let μ := (ν : Measure (C(UnitTorus, ℂ) × ℝ)).prod (gaussianReal 0 1)
    ‖(∫ p, G ((σ : ℂ) * Complex.I) p ∂μ) - ∫ p, G 0 p ∂μ‖ ≤
      (σ / g) * (boundaryGaussianFirstAbs + |a|) := by
  let g := coupling strength ε
  let G (z : ℂ) (p : (C(UnitTorus, ℂ) × ℝ) × ℝ) :=
    Complex.exp (((a * p.2 : ℝ) : ℂ) * Complex.I) *
      fixedMassResolventPhase m hm strength ε counterterm z g s w f
        (p.1.1 + ContinuousMap.const UnitTorus (p.2 : ℂ), p.1.2)
  let μ := (ν : Measure (C(UnitTorus, ℂ) × ℝ)).prod (gaussianReal 0 1)
  letI : IsProbabilityMeasure (ν : Measure (C(UnitTorus, ℂ) × ℝ)) := ν.2
  letI : IsFiniteMeasure (ν : Measure (C(UnitTorus, ℂ) × ℝ)) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : SFinite (ν : Measure (C(UnitTorus, ℂ) × ℝ)) := by
    let M (n : ℕ) : Measure (C(UnitTorus, ℂ) × ℝ) := if n = 0 then ν else 0
    refine ⟨⟨M, fun n ↦ ?_, ?_⟩⟩
    · dsimp only [M]
      split <;> infer_instance
    · ext A hA
      rw [Measure.sum_apply _ hA]
      have hM (n : ℕ) : M n A = if n = 0 then (ν : Measure _) A else 0 := by
        by_cases h : n = 0 <;> simp [M, h]
      simp_rw [hM, tsum_ite_eq]
  letI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure ((ν : Measure (C(UnitTorus, ℂ) × ℝ)).prod (gaussianReal 0 1))
    infer_instance
  let z : ℂ := (σ : ℂ) * Complex.I
  have hz : 0 < z.im := by simpa [z, Complex.mul_im] using hσ
  have hMeas (u : ℂ) : Measurable (G u) := by
    have hp : Continuous (fun p : (C(UnitTorus, ℂ) × ℝ) × ℝ ↦
        (p.1.1 + ContinuousMap.const UnitTorus (p.2 : ℂ), p.1.2)) :=
      ((continuous_fst.comp continuous_fst).add
        (continuous_unitTorusConstantNoise.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)
    refine Measurable.mul ?_ ((measurable_fixedMassResolventPhase m hm strength ε counterterm
      u g s w f).comp hp.measurable)
    exact (by fun_prop : Continuous (fun p : (C(UnitTorus, ℂ) × ℝ) × ℝ ↦
      Complex.exp (((a * p.2 : ℝ) : ℂ) * Complex.I))).measurable
  have hAe : ∀ᵐ p ∂μ, ∀ x, conj (p.1.1 x) = p.1.1 x :=
    (Measure.quasiMeasurePreserving_fst (μ := (ν : Measure (C(UnitTorus, ℂ) × ℝ)))
      (ν := gaussianReal 0 1)).ae hReal
  have hInt (u : ℂ) (hu : u = 0 ∨ 0 < u.im) : Integrable (G u) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hMeas u).aestronglyMeasurable ?_
    filter_upwards [hAe] with p hp
    have hC : ∀ x, conj ((p.1.1 + ContinuousMap.const UnitTorus (p.2 : ℂ)) x) =
        (p.1.1 + ContinuousMap.const UnitTorus (p.2 : ℂ)) x := by
      intro x
      simp [ContinuousMap.add_apply, ContinuousMap.const_apply, hp]
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rcases hu with rfl | hu
    · exact (norm_fixedMassResolventPhase_zero m hm strength ε counterterm g s w f _ hC).le
    · exact norm_fixedMassResolventPhase_le_one m hm strength ε counterterm g hg hu s w f hw _ hC
  have hIntZ := hInt z (Or.inr hz)
  have hInt0 := hInt 0 (Or.inl rfl)
  change ‖(∫ p, G z p ∂μ) - ∫ p, G 0 p ∂μ‖ ≤
    (σ / g) * (boundaryGaussianFirstAbs + |a|)
  rw [integral_prod (μ := (ν : Measure (C(UnitTorus, ℂ) × ℝ))) (G z) hIntZ,
    integral_prod (μ := (ν : Measure (C(UnitTorus, ℂ) × ℝ))) (G 0) hInt0,
    ← integral_sub hIntZ.integral_prod_left hInt0.integral_prod_left]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hIntZ.integral_prod_left.sub hInt0.integral_prod_left).norm
    (integrable_const (σ / g * (boundaryGaussianFirstAbs + |a|))) ?_).trans_eq ?_
  · exact hReal.mono fun p hp ↦
      norm_originalResolvent_gaussian_boundary_le m hm strength ε counterterm s w f hw p hp hg a hσ
  · simp [integral_const, measureReal_def]

end
end FixedMass
