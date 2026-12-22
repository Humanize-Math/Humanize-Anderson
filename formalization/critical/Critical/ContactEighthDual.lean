import Critical.ContactEighthState
import Critical.ContactScalarVariance

/-! The quarter-time anisotropic heat test is a contraction of the
isotropic eighth-time test, including matrices on the cube boundary. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 470000

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)


variable {C A : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖y.b.V z‖ ≤ C)
  (Q : ProbabilityMeasure Ω)

local notation "ν₀" => (Q : Measure Ω)

include ha hc h in
theorem eighth_transfer (hA : 0 ≤ A) (v : UnitTorusL2)
    (hp : ∀ x, (∫ z, ‖⟪physicalHeatVector y.eighth x,y.field z v⟫_ℂ‖^58 ∂ν₀) ≤ A)
    (x : UnitTorus) : (∫ z, ‖⟪y.reducedVector x,y.field z v⟫_ℂ‖^58 ∂ν₀) ≤ A :=
  Dual.transfer_vectors (y.contract_eighth hG ha) (y.field_meas v) (y.field_bound hc h v) hA hp x

include ha hc h in
theorem eighth_pair (hA : 0 ≤ A)
    (hp : ∀ x v, (∫ z, ‖physicalHeatSmoothedKernel y.eighth (y.field z) (x,v)‖^58 ∂ν₀) ≤ A)
    (x v : UnitTorus) : (∫ z, ‖⟪y.reducedVector x,y.field z (y.reducedVector v)⟫_ℂ‖^58 ∂ν₀) ≤ A := by
  have he (z : Ω) (u v : UnitTorusL2) :
      ‖⟪u,y.field z v⟫_ℂ‖ = ‖⟪v,y.field z u⟫_ℂ‖ := by
    conv_rhs => rw [← Complex.norm_conj,inner_conj_symm,y.field_symmetric]
  simp only [physicalHeatSmoothedKernel] at hp
  have hl (s : UnitTorus) : (∫ z,
      ‖⟪y.reducedVector v,y.field z (physicalHeatVector y.eighth s)⟫_ℂ‖^58 ∂ν₀) ≤ A :=
    y.eighth_transfer hG ha hc h Q hA (physicalHeatVector y.eighth s) (fun t => hp t s) v
  refine y.eighth_transfer hG ha hc h Q hA (y.reducedVector v) ?_ x
  intro t
  simp_rw [he _ _ (y.reducedVector v)]
  exact hl t

include hc h in
theorem raw_integrable_power (x v : UnitTorus) :
    Integrable (fun z => ‖y.rawKernel (le_refl (1/4:ℝ)) z (x,v)‖^58) ν₀ := by
  simp_rw [y.quarter_field,norm_mul,mul_pow]
  exact (Dual.integrable_power (y.field_meas _) (y.field_bound hc h (y.reducedVector v))
    (y.reducedVector x)).const_mul _

end Critical.Trajectory.FirstContact.Contact
