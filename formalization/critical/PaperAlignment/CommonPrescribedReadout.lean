import PaperAlignment.CommonPrescribedCoupling
import PaperAlignment.CommonPrescribedMotion
import PaperAlignment.CommonPrescribedSmoothing

/-! The derivative and the coupled finite difference are both controlled
by the same smoothed direction. The two physical matrices can differ. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens Method.Vary.Lens.Annular
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedReadoutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Z Y Ω : Type} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Ω]
  {s δ σ ρ : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (y : Exposure Z hₐ s δ) (hs : 0 < σ)
  (hρ : 0 < ρ) (hr : ρ < 1/32)
local notation "a₀" => matrixHeat Gₐ hₐ
local notation "F" => RealAxis.HeatSymbol.F a₀ s
local notation "S" => smoothing hₐ s hρ

private theorem tensorEstimate {U V : Operator} {u w : ℝ} (hu : ‖U‖ ≤ u) (hw : ‖V‖ ≤ w) :
    ‖U * V‖ ≤ u*w :=
  (norm_mul_le _ _).trans (mul_le_mul hu hw (norm_nonneg _) ((norm_nonneg _).trans hu))

include hs hρ hr

theorem outer_smoothed (z : Z) (T : Operator) :
    ‖fderiv ℝ (out hₐ s σ) (y.resolved z) T‖ ≤ ((σ⁻¹)^2*(4/time s)^2) * ‖S * T * S‖ := by
  let c := y.resolved z
  have he : Pin.shift c T 0 = c := by simp [Pin.shift]
  have hl : HasDerivAt (fun t => raw a₀ s (Pin.shift c T t)) (-(F*T*F)) 0 :=
    ((((Pin.shift_deriv c T).sub_const ((a₀).shortGreen s)).const_mul F).mul_const F).neg
  have hh : HasFDerivAt (out hₐ s σ) (fderiv ℝ (out hₐ s σ) (y.resolved z)) (Pin.shift c T 0) := by
    rw [he];exact ((outer_smooth y hs z).differentiableAt le_rfl).hasFDerivAt
  have h₀ := outer_unit y hs z
  have hg := ((smooth h₀).differentiableAt le_rfl).hasFDerivAt
  have hg' : HasFDerivAt (green (principal (matrixKinetic Gₐ hₐ) - (Complex.I*(σ:ℂ)) • free.G) 0)
      (fderiv ℝ (green (principal (matrixKinetic Gₐ hₐ) - (Complex.I*(σ:ℂ)) • free.G) 0) (raw a₀ s (y.resolved z)))
      (raw a₀ s (Pin.shift c T 0)) := by rw [he];exact hg
  have hq := hg'.comp_hasDerivAt 0 hl
  change HasDerivAt (out hₐ s σ ∘ Pin.shift c T) _ _ at hq
  have hu := (hh.comp_hasDerivAt 0 (Pin.shift_deriv c T)).unique hq
  rw [hu,derivative h₀,norm_neg]
  have hv := smooth_sandwich hₐ s hρ hr T
  have hn := (norm_neg (F*T*F)).le.trans hv
  refine (tensorEstimate (tensorEstimate (outer_norm y hs z) hn)
    (outer_norm y hs z)).trans_eq ?_
  ring

theorem detector_smoothed (z : Z) (f : UnitTorusL2) (T : Operator) :
    ‖fderiv ℝ (reading hₐ s σ f) (y.resolved z) T‖ ≤
      Scalar.price (time s) σ f * ‖S * T * S‖ := by
  have hc := (outer_smooth y hs z).differentiableAt le_rfl
  have hu := ok y hs f z
  have hd := (Scalar.test_smooth f hu).differentiableAt le_rfl
  rw [reading,fderiv_comp _ hd hc,ContinuousLinearMap.comp_apply,Scalar.price,mul_assoc]
  exact (Scalar.test_deriv f hu _).trans (mul_le_mul_of_nonneg_left
    (outer_smoothed y hs hρ hr z T) (sq_nonneg _))

omit hs hr
variable (p : Exposure Z hₐ s δ) (q : Exposure Y hₐ s δ)
variable {P : ProbabilityMeasure Z} {Q : ProbabilityMeasure Y} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → Z} {b : Ω → Y}

theorem smooth_integrable (ha : MeasurePreserving a μ (P : Measure Z))
    (hb : MeasurePreserving b μ (Q : Measure Y)) :
    Integrable (fun w => ‖S * (p.resolved (a w) - q.resolved (b w)) * S‖) μ := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  letI : SecondCountableTopology UnitTorusL2 := inferInstance
  have hm := RandomPrincipal.measurable_norm
    (fun w => S * (p.resolved (a w) - q.resolved (b w)) * S)
    (fun u => by
      have hh : Measurable (fun A : Operator => A (S u)) :=
        (show Continuous (fun A : Operator => A (S u)) by fun_prop).measurable
      simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply]
      exact (S).continuous.measurable.comp
        ((hh.comp (p.measurable.comp ha.measurable)).sub (hh.comp (q.measurable.comp hb.measurable))))
  refine (integrable_const (‖S‖ * (time s/δ + time s/δ) * ‖S‖)).mono' hm.aestronglyMeasurable ?_
  refine .of_forall fun w => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_sub_le _ _).trans (add_le_add (p.bound _) (q.bound _))

include hr hs in
theorem average_smoothed (f : UnitTorusL2) (ha : MeasurePreserving a μ (P : Measure Z))
    (hb : MeasurePreserving b μ (Q : Measure Y)) :
    |p.average P σ f - q.average Q σ f| ≤ Scalar.price (time s) σ f *
      ∫ w, ‖S * (p.resolved (a w) - q.resolved (b w)) * S‖ ∂μ := by
  refine (p.average_difference q f hs ha hb).trans ?_
  rw [Scalar.price,← mul_assoc, mul_assoc (‖f‖^2 * (σ⁻¹)^2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine integral_mono (p.coupled_integrable q ha hb)
    ((p.smooth_integrable hρ q ha hb).const_mul _) ?_
  intro w
  exact smooth_sandwich hₐ s hρ hr _

#print axioms average_smoothed
#print axioms detector_smoothed
end Critical.Shield.Prescribed.Exposure
