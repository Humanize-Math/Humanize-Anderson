import Critical.ContactVolumeTensor
import Critical.ContactVolumeCenter

/-! The effective operator can be tested using the isotropic
heat vectors of the physical cumulant estimates. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 470000

open Shield.Alarm.Mass
variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)



open Stay.Source.EndpointKernel HeatBudget Shield.Alarm.Mass.Force
variable (Q : ProbabilityMeasure Ω)
local notation "μ" => (Q : Measure Ω)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

theorem field_controlled {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖y.b.V z‖ ≤ C) :
    Controlled y.field := by
  have ht := y.positive
  have hd := y.pos
  exact ⟨y.field_meas,⟨C+C*(y.S/δ)*C,by positivity,fun z g => y.field_bound hc h g z⟩,
    y.field_symmetric⟩

theorem reduced_density (z : Ω) (a : Edge) :
    let F := sample y.field y.reducedVector a
    y.originDensity Q (le_refl (1/4:ℝ)) z a =
      (y.S:ℂ) * (F z - ∫ w, F w ∂μ) := by
  rcases a with ⟨a,b⟩
  simp only [originDensity,kernelAverage,y.quarter_field,integral_const_mul,
    HeatBudget.sample,HeatBudget.probe,mul_sub]

theorem reduced_covariance (h : Controlled y.field) (a : Two) :
    cov Q (y.originDensity Q (le_refl (1/4:ℝ))) a =
      (y.S:ℂ)^2 * cross μ y.field y.reducedVector y.reducedVector (a.1.swap,a.2) := by
  have he := h.centered μ (p := y.reducedVector) a.1 a.2
  dsimp only at he
  rw [← he,EndpointKernel.cov,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [EndpointKernel.two,y.reduced_density,map_mul,Complex.conj_ofReal]
  ring

include ha in
theorem physical_covariance (h : Controlled y.field) :
    (∫ z, ‖cov Q (y.originDensity Q (le_refl (1/4:ℝ))) z‖ ∂Measure.prod ρ ρ) ≤
      y.S^2 * ∫ z, ‖tensor (I := Fin 2) μ y.field (-y.s) z‖ := by
  simp_rw [y.reduced_covariance Q h,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg y.positive.le]
  rw [integral_const_mul,← second_eq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have he := exchange (fun a => ‖cross μ y.field y.reducedVector y.reducedVector a‖)
  exact he.trans_le (h.pair μ y.reduced_cont y.physical_cont (y.reduced_cost hG ha))

end Critical.Trajectory.FirstContact.Contact
