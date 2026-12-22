import PaperAlignment.VaryPositiveCenter

/-! Appendix H.2, with no decay condition on the deterministic test. -/
noncomputable section
namespace Critical.VaryPositive.Frame
open PAM4D FixedMass MeasureTheory Modes Filter Topology Trajectory.FirstContact
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance detailPositiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (p : Frame) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem damp_average {η : ℝ} (hη : 0 < η) (f : UnitTorusL2) :
    Tendsto (fun c : ℝ => M P (Contour.lifted (p.point c) φ W η f)) (cocompact ℝ) (𝓝 1) := by
  haveI : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have him (c : ℝ) (y : Ω) : 0 ≤ (Contour.lifted (p.point c) φ W η f y).im := by
    rw [Contour.lifted, Contour.entry_im _ _ hη]
    positivity
  have ht (y : Ω) : Tendsto (fun c => H (Contour.lifted (p.point c) φ W η f y)) (cocompact ℝ)
      (𝓝 1) := by
    have h := p.damp_zero φ W hη f y
    have h' : Tendsto (fun c => 1 - Complex.I * Contour.lifted (p.point c) φ W η f y)
        (cocompact ℝ) (𝓝 1) := by simpa using (h.const_mul Complex.I).const_sub 1
    simpa only [H,Function.comp_def,inv_one,Complex.one_re] using
      (Complex.continuous_re.tendsto _).comp (h'.inv₀ one_ne_zero)
  have he := tendsto_integral_filter_of_dominated_convergence (l := cocompact ℝ)
    (μ := (P : Measure Ω)) (F := fun c y => H (Contour.lifted (p.point c) φ W η f y)) (f := fun _ => 1)
    (fun _ => 1)
    (.of_forall fun c => (H_integrable P ((Contour.entry_measurable (p.point c) η f).comp (φ.measurable_sample W p.i.ε)).aemeasurable
      (.of_forall (him c))).aestronglyMeasurable)
    (.of_forall fun c => .of_forall fun y => (H_bounds _ (him c y)).2.1)
    (integrable_const _) (.of_forall ht)
  simpa [M] using he

/-- Every deterministic L² vector, without a smoothness or Fourier decay
assumption, can be used in the bounded detector. -/
theorem bounded_quadratic_escape (f : UnitTorusL2) :
    Tendsto (fun c : ℝ => ∫ ω, quadraticDetector (⟪f,p.value φ W c ω f⟫_ℂ).re
      ∂(P : Measure Ω)) (cocompact ℝ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun η : ℝ => η / p.g * boundaryGaussianFirstAbs)
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hid.div_const (p.g)).mul_const boundaryGaussianFirstAbs
  have hp : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,hl⟩ := (hp.and (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hη' : 0 < η := hη
  filter_upwards [(damp_average p φ W hη' f).eventually
    (lt_mem_nhds (show 1-ε/2 < (1:ℝ) by linarith))] with c hc
  have hh : Continuous (fun A : UnitTorusOperator => ⟪f,A f⟫_ℂ) := by fun_prop
  have hm : Measurable (realEntry (p.value φ W c) f) :=
    Complex.continuous_ofReal.measurable.comp <| Complex.continuous_re.measurable.comp <|
      hh.measurable.comp <| (p.point c).directInverse_measurable.comp (φ.measurable_sample W p.i.ε)
  have hi := H_integrable P hm.aemeasurable (ae_of_all _ fun y => by simp [realEntry])
  have he : (∫ ω, quadraticDetector (⟪f,p.value φ W c ω f⟫_ℂ).re ∂(P : Measure Ω)) =
      1 - M P (realEntry (p.value φ W c) f) := by
    simp_rw [← H_real]
    change (∫ ω, 1 - H (realEntry (p.value φ W c) f ω) ∂(P : Measure Ω)) = _
    rw [integral_sub (integrable_const _) hi,integral_const]
    simp [M]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (integral_nonneg (fun _ => quadraticDetector_nonneg _)),he]
  have ht' := Contour.compare (p.point c) φ W f hη'
  change |M P (realEntry (p.value φ W c) f) - M P (Contour.lifted (p.point c) φ W η f)| ≤
      η/p.g*boundaryGaussianFirstAbs at ht'
  linarith only [hc,hl,(abs_le.mp ht').1]

end Critical.VaryPositive.Frame
