import Critical.Resampling
import FixedMass.QuadraticTightnessBoundary

/-!
# Scalar contour comparison on the original inverse, §12

Shift only the constant Gaussian mode. The comparison holds at every
real mass and for every deterministic vector, without any moment bound
on the real inverse. The boundary theorem for bounded analytic functions
is the one from the 4d Anderson model.
-/
noncomputable section
namespace Critical.PhysicalContour
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Topology Resampling
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private def h (z : ℂ) := (1 - Complex.I*z)⁻¹

private theorem lower {z : ℂ} (hz : 0 ≤ z.im) : 1 ≤ ‖1 - Complex.I*z‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [Complex.mul_re,hz]

private theorem bounded {z : ℂ} (hz : 0 ≤ z.im) : ‖h z‖ ≤ 1 := by
  rw [h,norm_inv]
  exact inv_le_one_of_one_le₀ (lower hz)

variable (i : Cutoff) (c : ℝ) (f : UnitTorusL2)

private def entry (z : ℂ) (U : FieldSample) :=
  ⟪f, fixedMassShiftedInverseVersion 1 zero_lt_one i.strength i.ε (c-1) z U f⟫_ℂ

private def test (z : ℂ) (U : FieldSample) := h (entry i c f z U)

private theorem measurable (z : ℂ) : Measurable (test i c f z) := by
  have hh : Continuous (fun A : UnitTorusOperator => ⟪f,A f⟫_ℂ) := by fun_prop
  have hm : Measurable (entry i c f z) := hh.measurable.comp
    (measurable_fixedMassShiftedInverseVersion 1 zero_lt_one i.strength i.ε (c-1) z)
  exact (measurable_const.sub (measurable_const.mul hm)).inv

private theorem pos {U : FieldSample} (hU : ∀ x, conj (U x) = U x)
    {z : ℂ} (hz : z = 0 ∨ 0 < z.im) : 0 ≤ (entry i c f z U).im := by
  unfold entry
  rcases hz with rfl | hz
  · rw [fixedMassShiftedInverseVersion_zero,
      fixedMassRealInverse_inner_im_zero 1 zero_lt_one i.strength i.ε (c-1) U hU]
  · rw [fixedMassShiftedInverseVersion_inner_im 1 zero_lt_one
      i.strength i.ε (c-1) z hz.ne' U hU]
    positivity

private theorem at_real {U : FieldSample} (hU : ∀ x, conj (U x) = U x) (t : ℝ) :
    (entry i c f ((coupling i.strength i.ε : ℂ)*(t : ℂ)) U).im = 0 := by
  rw [entry,fixedMassShiftedInverseVersion_mul_constant]
  exact fixedMassRealInverse_inner_im_zero 1 zero_lt_one i.strength i.ε (c-1) _
    (fun x => by simp [hU]) f

private theorem analytic {U : FieldSample} {z : ℂ}
    (hi : AnalyticAt ℂ (fun w => fixedMassShiftedInverseVersion 1 zero_lt_one
      i.strength i.ε (c-1) w U) ((coupling i.strength i.ε : ℂ)*z))
    (hz : 0 ≤ (entry i c f ((coupling i.strength i.ε : ℂ)*z) U).im) :
    DifferentiableAt ℂ (fun w => test i c f ((coupling i.strength i.ε : ℂ)*w) U) z := by
  let L : UnitTorusOperator →L[ℂ] ℂ :=
    (innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 f)
  have he : DifferentiableAt ℂ
      (fun w => entry i c f ((coupling i.strength i.ε : ℂ)*w) U) z :=
    (L.differentiableAt.comp _ hi.differentiableAt).comp z (differentiableAt_id.const_mul _)
  exact ((differentiableAt_const _).sub (he.const_mul Complex.I)).inv
    (norm_pos_iff.mp (zero_lt_one.trans_le (lower hz)))

private theorem translate {U : FieldSample} (hU : ∀ x, conj (U x) = U x)
    {η : ℝ} (hη : 0 < η) (t : ℝ) :
    test i c f ((coupling i.strength i.ε : ℂ)*(t : ℂ) + (η : ℂ)*Complex.I) U =
      test i c f ((η : ℂ)*Complex.I) (U + ContinuousMap.const UnitTorus (t : ℂ)) := by
  let z := (η : ℂ)*Complex.I
  let g := coupling i.strength i.ε
  have hz : z.im ≠ 0 := by simpa [z] using hη.ne'
  have hg : ((g : ℂ)*(t : ℂ) + z).im ≠ 0 := by simpa [Complex.mul_im] using hz
  have h₁ := fixedMassShiftedInverseVersion_isDomainInverse 1 zero_lt_one
    i.strength i.ε (c-1) _ hg U hU
  have h₂ := fixedMassShiftedInverseVersion_isDomainInverse 1 zero_lt_one
    i.strength i.ε (c-1) z hz (U + ContinuousMap.const UnitTorus (t : ℂ))
    (fun x => by simp [hU])
  have he : fixedMassShiftedOperator 1 i.strength i.ε (c-1) ((g : ℂ)*(t : ℂ) + z) U =
      fixedMassShiftedOperator 1 i.strength i.ε (c-1) z
        (U + ContinuousMap.const UnitTorus (t : ℂ)) := by
    simp only [fixedMassShiftedOperator,fixedMassOperator_add_constant_mode,
      Complex.ofReal_mul,add_smul,g]
    abel
  rw [he] at h₁
  exact congrArg (fun A : UnitTorusOperator => h ⟪f,A f⟫_ℂ) (h₁.unique h₂)

/-- The normalized Gaussian coordinate moves by η/g. The real poles
form a Lebesgue null set, sufficient for the boundary identity. -/
private theorem conditional {U : FieldSample} (hU : ∀ x, conj (U x) = U x)
    {η : ℝ} (hη : 0 < η) :
    ‖(∫ t : ℝ, test i c f ((η : ℂ)*Complex.I) (U + ContinuousMap.const UnitTorus (t : ℂ))
        ∂gaussianReal 0 1) -
      ∫ t : ℝ, test i c f 0 (U + ContinuousMap.const UnitTorus (t : ℂ))
        ∂gaussianReal 0 1‖ ≤ η / coupling i.strength i.ε * boundaryGaussianFirstAbs := by
  let g := coupling i.strength i.ε
  let F (z : ℂ) := test i c f ((g : ℂ)*z) U
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have hz (z : ℂ) (h : 0 < z.im) : 0 < ((g : ℂ)*z).im := by
    simpa [Complex.mul_im] using mul_pos hg h
  have ha : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
    intro z h
    exact (analytic i c f
      (analyticAt_fixedMassShiftedInverseVersion 1 zero_lt_one i.strength i.ε (c-1)
        U (hz z h).ne' hU) (pos i c f hU (.inr (hz z h)))).differentiableWithinAt
  have hb (z : ℂ) (h : 0 < z.im) : ‖F z‖ ≤ 1 := bounded (pos i c f hU (.inr (hz z h)))
  have ht : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      Tendsto (fun u : ℝ => F ((t : ℂ)+(u : ℂ)*Complex.I)) (𝓝[>] 0) (𝓝 (F t)) := by
    have hu : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), IsUnit
        (fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1)
          (U + ContinuousMap.const UnitTorus (t : ℂ))) :=
      ae_iff.mpr ((fixedMassConstantPoles_countable 1 zero_lt_one
        i.strength i.ε (c-1) U hU hg.ne').measure_zero _)
    filter_upwards [hu] with t h
    have hc : ContinuousAt F (t : ℂ) :=
      (analytic i c f (analyticAt_fixedMassShiftedInverseVersion_real 1 zero_lt_one
        i.strength i.ε (c-1) t U h) (at_real i c f hU t).ge).continuousAt
    have hL : Continuous (fun u : ℝ => (t : ℂ)+(u : ℂ)*Complex.I) := by fun_prop
    have h₀ : Tendsto (fun u : ℝ => (t : ℂ)+(u : ℂ)*Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
      simpa using (hL.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    exact hc.tendsto.comp h₀
  have h₀ (t : ℝ) : F t = test i c f 0 (U + ContinuousMap.const UnitTorus (t : ℂ)) := by
    simp only [F,g,test,entry,fixedMassShiftedInverseVersion_mul_constant,
      fixedMassShiftedInverseVersion_zero]
  have h₁ (t : ℝ) : F ((t : ℂ) + ((η/g : ℝ) : ℂ)*Complex.I) =
      test i c f ((η : ℂ)*Complex.I) (U + ContinuousMap.const UnitTorus (t : ℂ)) := by
    have he : g*(η/g) = η := by field_simp
    unfold F
    rw [mul_add,← mul_assoc,← Complex.ofReal_mul g (η/g),he]
    exact translate i c f hU hη t
  have hh := norm_gaussian_verticalShift_sub_le F 0 ha hb ht (div_pos hη hg)
  simpa only [zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,abs_zero,add_zero,h₀,h₁]
    using hh


variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

private theorem product_compare {η : ℝ} (hη : 0 < η) :
    ‖(∫ y, test i c f ((η : ℂ)*Complex.I) (φ.sample W i.ε y) ∂(P : Measure Ω)) -
      ∫ y, test i c f 0 (φ.sample W i.ε y) ∂(P : Measure Ω)‖ ≤
        η / coupling i.strength i.ε * boundaryGaussianFirstAbs := by
  let μ := (P : Measure Ω).prod (gaussianReal 0 1)
  let F (z : ℂ) (x : Ω × ℝ) := test i c f z (field φ W i x)
  let z := (η : ℂ)*Complex.I
  have hz : 0 < z.im := by simpa [z] using hη
  have hu (ω : Ω) (x) : conj (residual φ W i ω x) = residual φ W i ω x := by
    apply Complex.conj_eq_iff_im.mpr
    simp [residual,φ.sample_real W i.ε]
  have hi (u : ℂ) (hu' : u = 0 ∨ 0 < u.im) : Integrable (F u) μ := by
    refine (integrable_const (1:ℝ)).mono'
      ((measurable i c f u).comp (field_measurable φ W i)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => bounded (pos i c f
      (U := field φ W i x) (fun k => by simp [field,hu]) hu')
  have he (u : ℂ) :
      (∫ y, test i c f u (φ.sample W i.ε y) ∂(P : Measure Ω)) = ∫ x, F u x ∂μ := by
    have hm := (measurable i c f u).aestronglyMeasurable (μ := (P : Measure Ω).map (φ.sample W i.ε))
    rw [← integral_map (φ.measurable_sample W i.ε).aemeasurable hm,← field_law φ W i]
    exact integral_map (field_measurable φ W i).aemeasurable (measurable i c f u).aestronglyMeasurable
  have i₁ := hi z (.inr hz)
  have i₀ := hi 0 (.inl rfl)
  rw [he,he,integral_prod (μ := (P : Measure Ω)) (F z) i₁,
    integral_prod (μ := (P : Measure Ω)) (F 0) i₀,
    ← integral_sub i₁.integral_prod_left i₀.integral_prod_left]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (i₁.integral_prod_left.sub i₀.integral_prod_left).norm
    (integrable_const (η / coupling i.strength i.ε * boundaryGaussianFirstAbs))
    (fun ω => conditional i c f (hu ω) hη)).trans_eq ?_
  simp

/-- Uniform in the mass c and in the deterministic vector f. -/
theorem compare {η : ℝ} (hη : 0 < η) :
    |(∫ y, ((1 - Complex.I*((⟪f,inverse φ W i c y f⟫_ℂ).re : ℂ))⁻¹).re ∂(P : Measure Ω)) -
      ∫ y, ((1 - Complex.I*⟪f,fixedMassShiftedInverseVersion 1 zero_lt_one
        i.strength i.ε (c-1) ((η : ℂ)*Complex.I) (φ.sample W i.ε y) f⟫_ℂ)⁻¹).re ∂(P : Measure Ω)| ≤
        η / coupling i.strength i.ε * boundaryGaussianFirstAbs := by
  have hu (y : Ω) (x) : conj (φ.sample W i.ε y x) = φ.sample W i.ε y x :=
    Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε y x)
  have he (y : Ω) :
      ((1 - Complex.I*((⟪f,inverse φ W i c y f⟫_ℂ).re : ℂ))⁻¹).re =
        (test i c f 0 (φ.sample W i.ε y)).re := by
    have h₀ : ((⟪f,inverse φ W i c y f⟫_ℂ).re : ℂ) = ⟪f,inverse φ W i c y f⟫_ℂ :=
      Complex.ext rfl (fixedMassRealInverse_inner_im_zero 1 zero_lt_one
        i.strength i.ε (c-1) (φ.sample W i.ε y) (hu y) f).symm
    rw [h₀,test,entry,fixedMassShiftedInverseVersion_zero]
    rfl
  have hi (u : ℂ) (hu' : u = 0 ∨ 0 < u.im) :
      Integrable (fun y => test i c f u (φ.sample W i.ε y)) (P : Measure Ω) :=
    (integrable_const (1:ℝ)).mono'
      ((measurable i c f u).comp (φ.measurable_sample W i.ε)).aestronglyMeasurable
      (ae_of_all _ fun y => bounded (pos i c f (hu y) hu'))
  let z := (η : ℂ)*Complex.I
  have hz : 0 < z.im := by simpa [z] using hη
  simp_rw [he]
  have h := (Complex.abs_re_le_norm _).trans (product_compare i c f φ W hη)
  have hr (u : ℂ) (hu' : u = 0 ∨ 0 < u.im) :
      (∫ y, test i c f u (φ.sample W i.ε y) ∂(P : Measure Ω)).re =
        ∫ y, (test i c f u (φ.sample W i.ε y)).re ∂(P : Measure Ω) :=
    (integral_re (hi u hu')).symm
  rw [Complex.sub_re,hr _ (.inr hz),hr 0 (.inl rfl),abs_sub_comm] at h
  exact h

end Critical.PhysicalContour

