import Critical.FixedShift

/-! Half-height centering for every fixed cutoff. Pass to the positive
imaginary axis first. Each bounded test has a limit there, and the loss
on returning to the real axis is uniform in the mass. Random sign probes
then give decay of the full detector. No spectral enumeration is needed. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory.FirstContact
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff)

namespace Trajectory.FirstContact
private theorem H_limit {η : ℝ} (hη : 0 < η) (f : UnitTorusL2) :
    Tendsto (fun c : ℝ => M P (physicalZ φ W i c η f)) (cocompact ℝ) (𝓝 1) := by
  haveI : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have him (c : ℝ) (y : Ω) : 0 ≤ (physicalZ φ W i c η f y).im := by
    have hr : ∀ x, conj (φ.sample W i.ε y x) = φ.sample W i.ε y x :=
      fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε y x)
    rw [physicalZ,fixedMassShiftedInverseVersion_inner_im _ _ _ _ _ _
      (by simpa using hη.ne') _ hr]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
      Complex.I_re,zero_mul,add_zero,mul_one]
    positivity
  have ht (y : Ω) : Tendsto (fun c => H (physicalZ φ W i c η f y)) (cocompact ℝ)
      (𝓝 1) := by
    have h := physicalZ_cocompact φ W i hη f y
    have h' : Tendsto (fun c => 1 - Complex.I * physicalZ φ W i c η f y)
        (cocompact ℝ) (𝓝 1) := by simpa using (h.const_mul Complex.I).const_sub 1
    simpa only [H,Function.comp_def,inv_one,Complex.one_re] using
      (Complex.continuous_re.tendsto _).comp (h'.inv₀ one_ne_zero)
  have he := tendsto_integral_filter_of_dominated_convergence (l := cocompact ℝ)
    (μ := (P : Measure Ω)) (F := fun c y => H (physicalZ φ W i c η f y)) (f := fun _ => 1)
    (fun _ => 1)
    (.of_forall fun c => (H_integrable P (physicalZ_measurable φ W i c η f).aemeasurable
      (.of_forall (him c))).aestronglyMeasurable)
    (.of_forall fun c => .of_forall fun y => (H_bounds _ (him c y)).2.1)
    (integrable_const _) (.of_forall ht)
  simpa [M] using he

theorem fixed_diag {w : Grid 4 → ℂ} (hw : FourierForm.Bounded w) (hr : FourierForm.flip w = w)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in cocompact ℝ, probeTest (physicalLaw φ W i c) MatrixProbe.diag w < ε := by
  obtain ⟨f,_,_,_,hf⟩ := FourierForm.physical_probe hw hr
  have ht : Tendsto (fun η : ℝ => η / coupling i.strength i.ε * boundaryGaussianFirstAbs)
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hid.div_const (coupling i.strength i.ε)).mul_const boundaryGaussianFirstAbs
  have hp : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,hl⟩ := (hp.and (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hη' : 0 < η := hη
  filter_upwards [(H_limit φ W i hη' f).eventually
    (lt_mem_nhds (show 1-ε/2 < (1:ℝ) by linarith))] with c hc
  have he : probeTest (physicalLaw φ W i c) MatrixProbe.diag w =
      1 - M P (realEntry (inverse φ W i c) f) :=
    probeTest_eq hw hf (kernel_measurable φ W i c).aemeasurable rfl
  rw [he]
  linarith only [hc,hl,(abs_le.mp (physical_lift φ W i c η f hη')).1]

theorem fixed_probe (z : MatrixProbe.Space) :
    Tendsto (fun c => probeTest (physicalLaw φ W i c) MatrixProbe.q z)
      (cocompact ℝ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h (j : Fin 4) := fixed_diag φ W i (MatrixProbe.tests_bounded z j)
    (MatrixProbe.tests_real z j) (show 0 < ε/4 by positivity)
  filter_upwards [eventually_all.mpr h] with c hc
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ probeTest _ _ _ from
    integral_nonneg fun _ => quadraticDetector_nonneg _)]
  by_contra! hle
  obtain ⟨j,hj⟩ := MatrixProbe.select z (physical_real_symmetric φ W i c) hle
  exact not_lt.mpr hj (hc j)

end Trajectory.FirstContact

theorem physical_profile : Profile (score ∘ physicalLaw φ W i) := by
  haveI : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  refine ⟨finite_continuous φ W i,finite_positive φ W i,tendsto_iff_seq_tendsto.mpr ?_⟩
  intro a ha
  exact quadratic_escape (fun n => physicalLaw φ W i (a n)) (MatrixProbe.law : Measure _)
    MatrixProbe.q MatrixProbe.measurable (by norm_num : (1:ℝ) ≤ 9)
    (fun _ => .of_forall MatrixProbe.moments) (.of_forall fun z => (fixed_probe φ W i z).comp ha)

theorem physical_center_exists :
    let w := weight (score ∘ physicalLaw φ W i)
    Integrable w ∧ Integrable (fun x => x * w x) ∧ 0 < ∫ x, w x := by
  have h := physical_profile φ W i
  exact ⟨h.integrable_weight,h.integrable_moment,h.mass_pos⟩

end Critical
