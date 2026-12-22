import PaperAlignment.CommonPrescribedOuter

noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens Method.Vary.Lens.Scalar
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedSensorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {s δ σ : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (y : Exposure Z hₐ s δ) (hs : 0 < σ)
  (f : UnitTorusL2)
local notation "a₀" => matrixHeat Gₐ hₐ

def reading {G : KineticMatrix} (h : matrixCube G (1/8)) (s σ : ℝ) (f : UnitTorusL2) :=
  test f ∘ out h s σ

def detector (η : ℝ) (f : UnitTorusL2) (z : Z) := test f (y.model.atDamping η z)

def average (P : ProbabilityMeasure Z) (η : ℝ) (f : UnitTorusL2) :=
  ∫ z, y.detector η f z ∂(P : Measure Z)

theorem average_eq (P : ProbabilityMeasure Z) (η : ℝ) :
    y.average P η f = M P (fun z => ⟪f,y.model.atDamping η z f⟫_ℂ) := rfl

theorem integrable (P : ProbabilityMeasure Z) (hσ : 0 < σ) :
    Integrable (y.detector σ f) (P : Measure Z) :=
  H_integrable P (Z := fun z => Lens.Scalar.entry f (y.model.atDamping σ z))
    (((Lens.Scalar.entry f).measurable.comp (y.model.atDamping_measurable σ)).aemeasurable)
    (.of_forall fun z => upper f _ z hσ)

include hs

theorem applies (z : Z) : y.detector σ f z = reading hₐ s σ f (y.resolved z) := by
  rw [detector,reading,Function.comp_apply,(y.outer_rule hs z).2]

theorem ok (z : Z) : 0 ≤ (Lens.Scalar.entry f (out hₐ s σ (y.resolved z))).im := by
  rw [← (y.outer_rule hs z).2]
  exact upper f _ z hs

theorem read_smooth (z : Z) : ContDiffAt ℝ 1 (reading hₐ s σ f) (y.resolved z) :=
  (test_smooth f (ok y hs f z)).comp _ (outer_smooth y hs z)

theorem read_cost (z : Z) :
    ‖fderiv ℝ (reading hₐ s σ f) (y.resolved z)‖ ≤ price (time s) σ f := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold price;positivity) ?_
  intro T
  have hc := (outer_smooth y hs z).differentiableAt le_rfl
  have hu := ok y hs f z
  have hd := (test_smooth f hu).differentiableAt le_rfl
  rw [reading,fderiv_comp _ hd hc,ContinuousLinearMap.comp_apply,price,mul_assoc]
  exact (test_deriv f hu _).trans (mul_le_mul_of_nonneg_left
    (outer_deriv y hs z T) (sq_nonneg _))

theorem read_gap (z z' : Z) :
    dist (reading hₐ s σ f (y.resolved z)) (reading hₐ s σ f (y.resolved z')) ≤
      price (time s) σ f * dist (y.resolved z) (y.resolved z') := by
  refine (test_lip f (ok y hs f z) (ok y hs f z')).trans ?_
  rw [dist_eq_norm,dist_eq_norm,price,mul_assoc]
  exact mul_le_mul_of_nonneg_left (outer_gap y hs z z') (sq_nonneg _)

def sensor : Tangent.Sensor y.resolved (y.detector σ f)
    (fun z => fderiv ℝ (reading hₐ s σ f) (y.resolved z)) where
  read := reading hₐ s σ f
  actual z := (y.applies hs f z).symm
  smooth := y.read_smooth hs f
  derivative z := ((y.read_smooth hs f z).differentiableAt le_rfl).hasFDerivAt
  bound := ⟨1,fun z => test_bound f (upper f _ z hs)⟩
  lip := by
    refine ⟨⟨price (time s) σ f, by unfold price;positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨z,rfl⟩ _ ⟨u,rfl⟩
    exact y.read_gap hs f z u

#print axioms sensor
end Critical.Shield.Prescribed.Exposure
