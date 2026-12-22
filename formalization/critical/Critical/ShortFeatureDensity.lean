import Critical.ShortFeatureVector

/-! A real centered density on endpoint pairs. Its amplitude at
finite cutoff only needs to be bounded in order to commute the
Bochner integrals. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Random Ω) (hd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖d.V ω‖ ≤ C)


omit [IsProbabilityMeasure μ] in
theorem field_meas : Measurable (Function.uncurry (fun ω => field hw (d.V ω))) := by
  let v := physicalHeatVector (L := 1) (smoothing_pos hw)
  have hv : Measurable v := (continuous_physicalHeatVector _).measurable
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun f ω => d.V ω f) (fun ω => (d.V ω).continuous) d.measurableV
  have hh : Continuous (fun p : UnitTorusL2 × UnitTorusL2 => ⟪p.1,p.2⟫_ℂ) :=
    continuous_fst.inner continuous_snd
  exact Complex.continuous_re.measurable.comp
    (hh.measurable.comp ((hv.comp measurable_snd.fst).prodMk
      (hm.comp ((hv.comp measurable_snd.snd).prodMk measurable_fst))))

include hd in
theorem field_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω p, ‖field hw (d.V ω) p‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := hd
  obtain ⟨D,hD,hk⟩ := exists_norm_physicalHeatSmoothedKernel_le (smoothing_pos hw)
  exact ⟨D*B,by positivity,fun ω p => (Complex.abs_re_le_norm _).trans
    ((hk _ p).trans (mul_le_mul_of_nonneg_left (hb ω) hD))⟩

def averageField (p : Ends) := ∫ ω, field hw (d.V ω) p ∂μ

theorem averageField_meas : Measurable (averageField hw μ d) := by
  have h := (field_meas hw d).comp (measurable_swap (α := Ends) (β := Ω))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

include hd in
theorem field_section (p : Ends) : Integrable (fun ω => field hw (d.V ω) p) μ := by
  obtain ⟨C,_,hb⟩ := field_bound hw d hd
  exact (integrable_const C).mono' ((field_meas hw d).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (.of_forall fun ω => hb ω p)

def centeredField (ω : Ω) (p : Ends) := field hw (d.V ω) p - averageField hw μ d p

include hd in
theorem centeredField_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω p, ‖centeredField hw μ d ω p‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := field_bound hw d hd
  refine ⟨C+C,by positivity,fun ω p => (norm_sub_le _ _).trans (add_le_add (hb ω p) ?_)⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (integral_mono (field_section hw μ d hd p).norm (integrable_const C)
    (fun ω => hb ω p)).trans_eq (by simp)

def physicalDensity (hd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖d.V ω‖ ≤ C) :
    Density μ endpointLaw := by
  let C := (centeredField_bound hw μ d hd).choose
  have hb := (centeredField_bound hw μ d hd).choose_spec.2
  have hm : Measurable (Function.uncurry (centeredField hw μ d)) :=
    (field_meas hw d).sub ((averageField_meas hw μ d).comp measurable_snd)
  have hi (ω : Ω) : Integrable (centeredField hw μ d ω) endpointLaw :=
    (integrable_const C).mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (hb ω))
  refine ⟨centeredField hw μ d,hm,hi,C,fun ω => ?_⟩
  exact (integral_mono (hi ω).abs (integrable_const C) (hb ω)).trans_eq (by simp [endpointLaw])

theorem physicalDensity_center (p : Ends) :
    (∫ ω, (physicalDensity hw μ d hd).w ω p ∂μ) = 0 := by
  change (∫ ω, field hw (d.V ω) p - averageField hw μ d p ∂μ) = 0
  rw [integral_sub (field_section hw μ d hd p) (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,averageField,sub_self]

end Critical.ShortTest.HeatVectors
