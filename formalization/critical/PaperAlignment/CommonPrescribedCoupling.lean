import PaperAlignment.CommonPrescribedSensor

/-! A common measure permits different noise realizations at the two
points.  No principal part equality for the bare samples is used. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens Method.Vary.Lens.Scalar
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedCouplingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Z Y Ω : Type} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Ω]
  {s δ σ : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (p : Exposure Z hₐ s δ) (q : Exposure Y hₐ s δ)
  (f : UnitTorusL2)
local notation "a₀" => matrixHeat Gₐ hₐ
local notation "F" => RealAxis.HeatSymbol.F a₀ s

theorem difference (z : Z) (y : Y) :
    p.model.V z - q.model.V y = -(F * (p.resolved z - q.resolved y) * F) := by
  simp only [model,RealAxis.HeatSymbol.effective,neg_sub_neg,← sub_mul,← mul_sub,
    sub_sub_sub_cancel_right]
  rw [show q.resolved y - p.resolved z = -(p.resolved z - q.resolved y) from (neg_sub _ _).symm,mul_neg,neg_mul]

theorem output_difference (hs : 0 < σ) (z : Z) (y : Y) :
    |p.detector σ f z - q.detector σ f y| ≤
      ‖f‖^2 * (σ⁻¹)^2 * ‖F * (p.resolved z - q.resolved y) * F‖ := by
  have he : p.model.atDamping σ z - q.model.atDamping σ y =
      p.model.atDamping σ z * (q.model.V y - p.model.V z) * q.model.atDamping σ y := by
    refine inverse_step (p.model.atDamping_spec σ hs z) (q.model.atDamping_spec σ hs y) ?_
    intro u
    simp only [RealAxis.damp,LinearMap.sub_apply,LinearMap.smul_apply,
      Sample.apply,ContinuousLinearMap.sub_apply,show p.model.ref.D = q.model.ref.D from rfl]
    abel
  rw [← Real.dist_eq,detector,detector]
  refine (test_lip f (upper f _ z hs) (upper f _ y hs)).trans ?_
  rw [dist_eq_norm,he,mul_assoc (‖f‖^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hc : ‖q.model.V y - p.model.V z‖ = ‖F * (p.resolved z - q.resolved y) * F‖ := by
    rw [norm_sub_rev,p.difference q,norm_neg]
  refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _)
    (q.model.atDamping_norm σ hs y) (norm_nonneg _) (by positivity)).trans ?_)
  rw [hc,sq]
  calc
    _ ≤ σ⁻¹ * ‖F * (p.resolved z - q.resolved y) * F‖ * σ⁻¹ := by
      gcongr
      exact p.model.atDamping_norm σ hs z
    _ = _ := by ring

variable {P : ProbabilityMeasure Z} {Q : ProbabilityMeasure Y} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → Z} {b : Ω → Y}

theorem coupled_integrable (ha : MeasurePreserving a μ (P : Measure Z))
    (hb : MeasurePreserving b μ (Q : Measure Y)) :
    Integrable (fun w => ‖F * (p.resolved (a w) - q.resolved (b w)) * F‖) μ := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  letI : SecondCountableTopology UnitTorusL2 := inferInstance
  have hm := RandomPrincipal.measurable_norm (fun w => p.model.V (a w) - q.model.V (b w))
    (fun u => ((p.model.meas u).comp ha.measurable).sub ((q.model.meas u).comp hb.measurable))
  simp_rw [p.difference q,norm_neg] at hm
  refine (integrable_const (‖F‖ * (time s/δ + time s/δ) * ‖F‖)).mono' hm.aestronglyMeasurable ?_
  refine .of_forall fun w => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_sub_le _ _).trans (add_le_add (p.bound _) (q.bound _))

omit [IsProbabilityMeasure μ] in
theorem average_transport (hs : 0 < σ) (ha : MeasurePreserving a μ (P : Measure Z)) :
    p.average P σ f = ∫ w, p.detector σ f (a w) ∂μ := by
  have hh := (p.integrable f P hs).aestronglyMeasurable
  rw [← ha.map_eq] at hh
  rw [average,← ha.map_eq,integral_map ha.measurable.aemeasurable hh]

theorem average_difference (hs : 0 < σ) (ha : MeasurePreserving a μ (P : Measure Z))
    (hb : MeasurePreserving b μ (Q : Measure Y)) :
    |p.average P σ f - q.average Q σ f| ≤ ‖f‖^2 * (σ⁻¹)^2 *
      ∫ w, ‖F * (p.resolved (a w) - q.resolved (b w)) * F‖ ∂μ := by
  have hi : Integrable (fun w => p.detector σ f (a w)) μ :=
    (ha.integrable_comp (p.integrable f P hs).aestronglyMeasurable).mpr (p.integrable f P hs)
  have hj : Integrable (fun w => q.detector σ f (b w)) μ :=
    (hb.integrable_comp (q.integrable f Q hs).aestronglyMeasurable).mpr (q.integrable f Q hs)
  rw [p.average_transport f hs ha,q.average_transport f hs hb,← integral_sub hi hj,
    ← Real.norm_eq_abs,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (hi.sub hj).norm ((p.coupled_integrable q ha hb).const_mul _) ?_
  intro w
  exact p.output_difference q f hs (a w) (b w)

#print axioms average_difference
end Critical.Shield.Prescribed.Exposure
