import PaperAlignment.VaryEndpointFrame
import Critical.RecordContour

/-! Half-height centering for a moving anisotropic matrix. We first go
to a fixed positive imaginary part. Gaussian translation of the
constant mode controls the return to the real axis uniformly in c. -/
noncomputable section
namespace Critical.VaryEndpoint.Frame
open PAM4D FixedMass MeasureTheory Modes Filter Topology Trajectory.FirstContact
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance endpointCenterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (p : Frame) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem damp_zero {η : ℝ} (hη : 0 < η) (f : UnitTorusL2) (y : Ω) :
    Tendsto (fun c => RecordContour.lifted (p.point c) φ W η f y) (cocompact ℝ) (𝓝 0) := by
  let ξ := φ.sample W p.i.ε y
  let z := Complex.I*(η:ℂ)
  let A := RealAxis.damp ((p.point 0).direct.A ξ) z
  let R (c : ℝ) := (p.point c).direct.atDamping η ξ
  have hh : Tendsto (fun c => R c f) (cocompact ℝ) (𝓝 0) := by
    refine shift_strong_zero hη A R (fun c => (p.point c).direct.atDamping_norm η hη ξ) ?_ f
    intro c u
    have hu : ∀ x, (ξ x).im = 0 := φ.sample_real W p.i.ε y
    have he : RealAxis.damp ((p.point c).direct.A ξ) z u =
        A u + (c:ℂ) • (u : UnitTorusL2) := by
      unfold A
      rw [RecordContour.direct _ hu,RecordContour.direct _ hu]
      change (p.point c).operator ξ u - z • (u:UnitTorusL2) =
        (p.point 0).operator ξ u - z • (u:UnitTorusL2) + (c:ℂ) • (u:UnitTorusL2)
      rw [Record.Point.operator_apply,Record.Point.operator_apply]
      simp only [point,atMass,Record.Point.kinetic,Record.Point.g,Complex.ofReal_sub,
        Complex.ofReal_zero,sub_smul,zero_smul]
      abel
    rw [← he]
    exact ((p.point c).direct.atDamping_spec η hη ξ).inverse_apply u
  have ha : Continuous (fun x : UnitTorusL2 => ⟪f,x⟫_ℂ) := by fun_prop
  simpa only [Function.comp_def,inner_zero_right] using (ha.tendsto 0).comp hh

private theorem H_limit {η : ℝ} (hη : 0 < η) (f : UnitTorusL2) :
    Tendsto (fun c : ℝ => M P (RecordContour.lifted (p.point c) φ W η f)) (cocompact ℝ) (𝓝 1) := by
  haveI : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have him (c : ℝ) (y : Ω) : 0 ≤ (RecordContour.lifted (p.point c) φ W η f y).im := by
    rw [RecordContour.lifted, RecordContour.entry_im _ _ hη]
    positivity
  have ht (y : Ω) : Tendsto (fun c => H (RecordContour.lifted (p.point c) φ W η f y)) (cocompact ℝ)
      (𝓝 1) := by
    have h := p.damp_zero φ W hη f y
    have h' : Tendsto (fun c => 1 - Complex.I * RecordContour.lifted (p.point c) φ W η f y)
        (cocompact ℝ) (𝓝 1) := by simpa using (h.const_mul Complex.I).const_sub 1
    simpa only [H,Function.comp_def,inv_one,Complex.one_re] using
      (Complex.continuous_re.tendsto _).comp (h'.inv₀ one_ne_zero)
  have he := tendsto_integral_filter_of_dominated_convergence (l := cocompact ℝ)
    (μ := (P : Measure Ω)) (F := fun c y => H (RecordContour.lifted (p.point c) φ W η f y)) (f := fun _ => 1)
    (fun _ => 1)
    (.of_forall fun c => (H_integrable P ((RecordContour.entry_measurable (p.point c) η f).comp (φ.measurable_sample W p.i.ε)).aemeasurable
      (.of_forall (him c))).aestronglyMeasurable)
    (.of_forall fun c => .of_forall fun y => (H_bounds _ (him c y)).2.1)
    (integrable_const _) (.of_forall ht)
  simpa [M] using he

theorem fixed_diag {w : Grid 4 → ℂ} (hw : FourierForm.Bounded w) (hr : FourierForm.flip w = w)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in cocompact ℝ, probeTest (p.law φ W c) MatrixProbe.diag w < ε := by
  obtain ⟨f,_,_,_,hf⟩ := FourierForm.physical_probe hw hr
  have ht : Tendsto (fun η : ℝ => η / p.g * boundaryGaussianFirstAbs)
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hid.div_const (p.g)).mul_const boundaryGaussianFirstAbs
  have hp : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,hl⟩ := (hp.and (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hη' : 0 < η := hη
  filter_upwards [(H_limit p φ W hη' f).eventually
    (lt_mem_nhds (show 1-ε/2 < (1:ℝ) by linarith))] with c hc
  have he : probeTest (p.law φ W c) MatrixProbe.diag w =
      1 - M P (realEntry (p.value φ W c) f) :=
    probeTest_eq (R := p.value φ W c) hw hf ((p.point c).original_measurable φ W).aemeasurable (p.law_eq φ W c)
  rw [he]
  have hi : |M P (realEntry (p.value φ W c) f) - M P (RecordContour.lifted (p.point c) φ W η f)| ≤
      η/p.g*boundaryGaussianFirstAbs := RecordContour.compare (p.point c) φ W f hη'
  linarith only [hc,hl,(abs_le.mp hi).1]

theorem fixed_probe (z : MatrixProbe.Space) :
    Tendsto (fun c => probeTest (p.law φ W c) MatrixProbe.q z)
      (cocompact ℝ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h (j : Fin 4) := p.fixed_diag φ W (MatrixProbe.tests_bounded z j)
    (MatrixProbe.tests_real z j) (show 0 < ε/4 by positivity)
  filter_upwards [eventually_all.mpr h] with c hc
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ probeTest _ _ _ from
    integral_nonneg fun _ => quadraticDetector_nonneg _)]
  by_contra! hle
  obtain ⟨j,hj⟩ := MatrixProbe.select z (p.real_symmetric φ W c) hle
  exact not_lt.mpr hj (hc j)


theorem profile : Profile (score ∘ p.law φ W) := by
  haveI : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  refine ⟨p.continuous_score φ W,p.positive φ W,tendsto_iff_seq_tendsto.mpr ?_⟩
  intro a ha
  exact quadratic_escape (fun n => p.law φ W (a n)) (MatrixProbe.law : Measure _)
    MatrixProbe.q MatrixProbe.measurable (by norm_num : (1:ℝ) ≤ 9)
    (fun _ => .of_forall MatrixProbe.moments) (.of_forall fun z => (p.fixed_probe φ W z).comp ha)

theorem center_exists :
    let w := weight (score ∘ p.law φ W)
    Integrable w ∧ Integrable (fun x => x * w x) ∧ 0 < ∫ x, w x := by
  have h := p.profile φ W
  exact ⟨h.integrable_weight,h.integrable_moment,h.mass_pos⟩

end Critical.VaryEndpoint.Frame
