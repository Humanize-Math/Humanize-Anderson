import Critical.NodeData
import Critical.Links
import Critical.FixedCenter

/-! Explicit bounds at the stages used in the real-axis argument, the mass
measurement and Appendix E. No integrability of an undamped inverse is needed. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

/-- Operator-norm closure of finite rank-one budgets characterizes the
sublevel sets of the nuclear norm, including the boundary of each set. -/
theorem nuclear_bound_iff (J : UnitTorusOperator) (C : ℝ) :
    ShortTest.NuclearTail J C 0 ↔ Nuclear J ∧ nuc J ≤ C :=
  ⟨fun h => ⟨h.nuclear,h.nuc_le⟩,fun h => h.1.tail.mono h.2 le_rfl⟩

namespace RealAxis.Return

/-- Simultaneous control of the two inverses and comparison to the real
part of the damped kernel for the very same physical return. -/
theorem recorded_return {μ : Law} (r : Return μ) :
    letI := r.space
    (∃ E : Set (r.Z × ℝ), MeasurableSet E ∧
      (normalProduct r.spec.model.p : Measure (r.Z × ℝ)).real E ≤
        2*r.D*Real.exp (-(r.ξ*r.N)/2) ∧
      ∀ ω ∉ E, Returned (r.z ω) (Real.exp (r.ξ*r.N)) (Real.exp (-3*(r.ξ*r.N)))) ∧
    BLBound (μ : Measure Fourier) (r.damped : Measure Fourier) r.error := by
  letI := r.space
  refine ⟨?_,r.comparison⟩
  have ht : 0 ≤ r.ξ*r.N := by
    have hc := r.spec.small
    have hb := r.spec.pos.1
    have ha := r.spec.pos.2.2.2.2
    exact mul_nonneg (by linarith) (zero_le_one.trans r.spec.pos.2.2.2.1)
  refine (realreturn_exp (z:=r.z) ht r.log r.radius kernel16_bounds.choose_spec.1
    kernel16_bounds.choose_spec.2.1 r.spec.model.measurable r.my
    r.spec.interpolated.excluded_measurable r.mc r.path.integral_end
    (fun ω => (r.path.nuclear_end ω).nonneg) ?_
    (r.spec.interpolated.excluded_rare r.rate) r.path.tracecomp).1
  intro ω hω
  obtain ⟨he,hg⟩ := r.valid ω hω
  obtain ⟨hx,hn⟩ := r.spec.interpolated.good_spectrum hω
  refine ⟨hg.regular ?_,?_,(r.path.nuclear_end ω).norm_le⟩
  · have hh := hg.dampA
    rw [he] at hh
    exact r.spec.model.shift_gap ω hn _ _ hh
  · intro R hR
    rw [he] at hR
    exact r.spec.model.real_on_gap ω hx hn R hR

end RealAxis.Return

namespace Readout

/-- Both normalized readings are displayed before the final observable is
formed. The exponent and coefficient are independent of the recorded data. -/
theorem highprec {c : ℝ} {s : Schedule c} (r : Rates s.budget)
    (Ω : Type*) [MeasurableSpace Ω] :
    0 < r.margin ∧ ∀ᶠ i in atTop, ∀ {μ : Law} {record : ℝ} (x : NodeData Ω r i μ record),
      |((s.data i).K⁻¹)^2 *
        (extrapolate (s.data i).n
          (fun j => ∫ ω, observation s i x.left j 0 ω ∂(x.ν : Measure Ω)) - (s.data i).K) -
        reading s i x.ρ x.right| ≤ r.pairCoeff * Real.exp (-r.margin * scale i) := by
  refine ⟨r.margin_pos,?_⟩
  filter_upwards [s.budget.physical,r.eventually Ω] with i hp he
  intro μ record x
  have h := (x.evaluation (he x.estimates)).mpbound
  exact h.trans (r.extrapolation hp x.estimates)

end Readout

namespace Trajectory.FirstContact
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff)

/-- First send the mass to either infinity, keeping the height fixed. -/
theorem positive_height_limit {η : ℝ} (hη : 0 < η) (f : UnitTorusL2) :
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

/-- Every deterministic L² vector, without a smoothness or Fourier decay
assumption, can be used in the bounded detector. -/
theorem bounded_quadratic_escape (f : UnitTorusL2) :
    Tendsto (fun c : ℝ => ∫ ω, quadraticDetector (⟪f,inverse φ W i c ω f⟫_ℂ).re
      ∂(P : Measure Ω)) (cocompact ℝ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun η : ℝ => η / coupling i.strength i.ε * boundaryGaussianFirstAbs)
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hid.div_const (coupling i.strength i.ε)).mul_const boundaryGaussianFirstAbs
  have hp : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,hl⟩ := (hp.and (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hη' : 0 < η := hη
  filter_upwards [(positive_height_limit φ W i hη' f).eventually
    (lt_mem_nhds (show 1-ε/2 < (1:ℝ) by linarith))] with c hc
  have hh : Continuous (fun A : UnitTorusOperator => ⟪f,A f⟫_ℂ) := by fun_prop
  have hm : Measurable (realEntry (inverse φ W i c) f) :=
    Complex.continuous_ofReal.measurable.comp <| Complex.continuous_re.measurable.comp <|
      hh.measurable.comp <| (measurable_fixedMassInverseVersion 1 zero_lt_one
        i.strength i.ε (c-1)).comp (φ.measurable_sample W i.ε)
  have hi := H_integrable P hm.aemeasurable (ae_of_all _ fun y => by simp [realEntry])
  have he : (∫ ω, quadraticDetector (⟪f,inverse φ W i c ω f⟫_ℂ).re ∂(P : Measure Ω)) =
      1 - M P (realEntry (inverse φ W i c) f) := by
    simp_rw [← H_real]
    change (∫ ω, 1 - H (realEntry (inverse φ W i c) f ω) ∂(P : Measure Ω)) = _
    rw [integral_sub (integrable_const _) hi,integral_const]
    simp [M]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (integral_nonneg (fun _ => quadraticDetector_nonneg _)),he]
  linarith only [hc,hl,(abs_le.mp (physical_lift φ W i c η f hη')).1]

end Trajectory.FirstContact
end Critical
end
