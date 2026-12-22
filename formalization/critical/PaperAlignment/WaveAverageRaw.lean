import PaperAlignment.WaveAverageScale

/-! The two-sided smoothing of the actual difference of the screened
resolvent and its free counterpart. This kernel has a deterministic
bound at fixed cutoff. No operator-valued mean is taken. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact Trajectory.FirstContact.Contact Modes Readout
open Stay RealAxis RealAxis.HeatSymbol
attribute [local instance] Critical.fourier_separable
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {Q : ProbabilityMeasure Ω}
  {n : ℕ} (y : Contact Ω δ)
local notation "μ₀" => (Q : Measure Ω)

namespace Width
variable {y} (w : Width y)

def core (ω : Ω) : UnitTorusOperator :=
  w.split * (-y.unsmoothed.V ω) * w.split

def raw (ω : Ω) (z : Edge) : ℂ :=
  physicalHeatSmoothedKernel w.strip_pos (w.core ω) z

def centered (Q : ProbabilityMeasure Ω) (ω : Ω) (p : Edge) :=
  w.raw ω p - ∫ x, w.raw x p ∂(Q : Measure Ω)

theorem measured_core (f : UnitTorusL2) : Measurable (fun ω => w.core ω f) :=
  w.split.continuous.measurable.comp (y.unsmoothed.meas (w.split f)).neg

theorem measured_raw : Measurable (Function.uncurry w.raw) := by
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun f ω => w.core ω f) (fun ω => (w.core ω).continuous) w.measured_core
  let v := physicalHeatVector (L := 1) w.strip_pos
  have hv : Measurable v := (continuous_physicalHeatVector _).measurable
  have hh : Continuous (fun p : UnitTorusL2 × UnitTorusL2 => ⟪p.1,p.2⟫_ℂ) :=
    continuous_fst.inner continuous_snd
  exact hh.measurable.comp ((hv.comp measurable_snd.fst).prodMk
    (hm.comp ((hv.comp measurable_snd.snd).prodMk measurable_fst)))

theorem raw_bound : ∃ U : ℝ, 0 ≤ U ∧ ∀ ω p, ‖w.raw ω p‖ ≤ U := by
  obtain ⟨D,hD,hh⟩ := exists_norm_physicalHeatSmoothedKernel_le w.strip_pos
  have hs := y.positive
  have hd := y.pos
  refine ⟨D*(‖w.split‖*(y.S/δ + y.S)*‖w.split‖),by positivity,fun ω z => (hh _ _).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hD
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _))
  rw [norm_neg]
  change ‖-(y.G ω - y.a.shortGreen y.s)‖ ≤ _
  rw [norm_neg]
  exact (norm_sub_le _ _).trans (add_le_add (y.solve ω).choose_spec.2 (y.data ω).short)

theorem raw_stationary (hs : Covariant Q y.unsmoothed) : StationaryField Q w.raw := by
  constructor
  · intro p
    have hh : Measurable (fun ω : Ω => (ω,p)) := measurable_id.prodMk measurable_const
    have hu := w.measured_raw.comp hh
    simp only [Function.comp_def,Function.uncurry_apply_pair] at hu
    exact hu
  intro z
  obtain ⟨π,hl,hr,ht⟩ := hs z
  refine ⟨π,hl,hr,?_⟩
  have he (v : UnitTorusL2) :
      w.split (torusTranslationIsometry z v) = torusTranslationIsometry z (w.split v) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [repr_shift,split,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
      repr_shift,mul_assoc]
  filter_upwards [ht] with a ha
  rintro ⟨x₁,x₂⟩
  simp only [move,raw,core,physicalHeatSmoothedKernel,← physicalHeatVector_translate,
    ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.neg_apply,ha,← map_neg,
    LinearIsometryEquiv.inner_map_map]

theorem raw_integrable (Q : ProbabilityMeasure Ω) :
    Integrable (Function.uncurry w.raw) ((Q : Measure Ω).prod νₑ) := by
  obtain ⟨U,_,hU⟩ := w.raw_bound
  exact (integrable_const U).mono' w.measured_raw.aestronglyMeasurable
    (.of_forall fun p => hU p.1 p.2)

theorem raw_point (Q : ProbabilityMeasure Ω) (p : Edge) :
    Integrable (fun ω => w.raw ω p) (Q : Measure Ω) := by
  obtain ⟨U,_,hU⟩ := w.raw_bound
  exact (integrable_const U).mono'
    (w.measured_raw.comp (measurable_id.prodMk (measurable_const (a:=p)))).aestronglyMeasurable
    (.of_forall fun ω => hU ω p)

theorem raw_sample (ω : Ω) : Integrable (w.raw ω) νₑ := by
  obtain ⟨U,_,hU⟩ := w.raw_bound
  exact (integrable_const U).mono'
    (w.measured_raw.comp ((measurable_const (a:=ω)).prodMk measurable_id)).aestronglyMeasurable
    (.of_forall (hU ω))
end Width

end Kernel
end Critical.Waves
end
