import Critical.ContactHeatMoment
import Critical.ContactHeatSymmetry
import Critical.ContactCrudeOrigin

/-! A single 58th moment at the quarter-time kernel suffices for
both first-contact estimates. The constant is unchanged. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source.EndpointKernel
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type*} [MeasurableSpace Ω] {δ g A : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  (ha : y.a = matrixHeat b.G b.cube)

local notation "ν₀" => (Q : Measure Ω)

include ha in
theorem transfer_right (hA : 0 ≤ A) (f : UnitTorusL2)
    (h : ∀ x, (∫ z, ‖⟪f,(y.rawSource Q b).W z (y.quarterVector x)⟫_ℂ‖^58 ∂ν₀) ≤ A)
    (v : UnitTorus) : (∫ z, ‖⟪f,(y.rawSource Q b).W z (y.bridgeVector v)⟫_ℂ‖^58 ∂ν₀) ≤ A := by
  have he (z : Ω) (u : UnitTorusL2) :
      ‖⟪f,(y.rawSource Q b).W z u⟫_ℂ‖ = ‖⟪u,(y.rawSource Q b).W z f⟫_ℂ‖ := by
    rw [y.fluctuation_sym Q b,Complex.norm_conj]
  simp_rw [he] at h ⊢
  exact y.transfer_moment b.cube ha ((y.rawSource Q b).W_apply (measurable_const (a := f)))
    (fun z => y.fluctuation_bound Q b z f) hA h v

include ha in
theorem quarter_point (h : Covariant Q y.unsmoothed)
    (hp : y.ReducedPoint Q (le_refl (1/4:ℝ)) g) : y.PointMoment Q g := by
  let A := (Source.factor g*g/(Real.sqrt y.S)^4)^58
  have hA : 0 ≤ A := Even.pow_nonneg (by decide : Even 58) _
  have hs := y.density_stationary Q b (le_refl (1/4:ℝ)) h
  rw [y.origin_eq Q b] at hs
  have hu (x v : UnitTorus) :
      (∫ z, ‖⟪y.quarterVector x,(y.rawSource Q b).W z (y.quarterVector v)⟫_ℂ‖^58 ∂ν₀) ≤ A := by
    simp_rw [← y.density_quarter Q b]
    rw [Source.uniform_moment hs (x,v)]
    exact hp _
  intro v
  simp_rw [y.density_bridge Q b]
  exact y.transfer_moment b.cube ha
    ((y.rawSource Q b).W_apply (measurable_const (a := y.bridgeVector v)))
    (fun z => y.fluctuation_bound Q b z (y.bridgeVector v)) hA
    (fun x => y.transfer_right Q b ha hA (y.quarterVector x) (hu x) v) 0

end Critical.Trajectory.FirstContact.Contact
