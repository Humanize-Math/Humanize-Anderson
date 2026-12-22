import Critical.ContactHeatDual
import Critical.StayMaximum

/-! The maximum principle tested on the dual vector of the target moment. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)


open Dual
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A C : ℝ} {F : Ω → UnitTorusL2}

theorem Dual.transfer_vectors {q p : UnitTorus → UnitTorusL2}
    (contract : ∀ f : UnitTorusL2, ∀ {D : ℝ}, 0 ≤ D →
      (∀ x, ‖⟪q x,f⟫_ℂ‖ ≤ D) → ∀ v, ‖⟪p v,f⟫_ℂ‖ ≤ D) (hm : Measurable F) (h : ∀ z, ‖F z‖ ≤ C) (hA : 0 ≤ A)
    (hp : ∀ x, (∫ z, ‖⟪q x,F z⟫_ℂ‖^58 ∂μ) ≤ A)
    (v : UnitTorus) : (∫ z, ‖⟪p v,F z⟫_ℂ‖^58 ∂μ) ≤ A := by
  let f := p v
  let B := ∫ z, ‖⟪f,F z⟫_ℂ‖^58 ∂μ
  let H (z : Ω) := Dual.dual ⟪f,F z⟫_ℂ • F z
  have hb : 0 ≤ B := integral_nonneg fun _ => by positivity
  have hi : Integrable H μ := integrable_dual hm h f
  have he : ‖⟪f,∫ z, H z ∂μ⟫_ℂ‖ = 58*B := by
    rw [← integral_inner hi]
    simp only [H,inner_smul_right,dual_pair]
    rw [integral_complex_ofReal,integral_const_mul,Complex.norm_real]
    exact Real.norm_of_nonneg (by change 0 ≤ 58*B; positivity)
  have hl (x : UnitTorus) : ‖⟪q x,∫ z, H z ∂μ⟫_ℂ‖ ≤ 57*B + A := by
    let u := q x
    have ha' := (integrable_power (μ := μ) hm h f).const_mul (57:ℝ)
    have hu := integrable_power (μ := μ) hm h u
    rw [← integral_inner hi]
    refine (norm_integral_le_of_norm_le (ha'.add hu)
      (.of_forall fun z => ?_)).trans ?_
    · change ‖⟪u,Dual.dual ⟪f,F z⟫_ℂ • F z⟫_ℂ‖ ≤ _
      rw [inner_smul_right]
      exact dual_bound _ _
    · rw [integral_add' ha' hu,integral_const_mul]
      exact add_le_add le_rfl (hp x)
  have hnn : 0 ≤ 57*B + A := add_nonneg (mul_nonneg (by norm_num) hb) hA
  have hu := contract (∫ z, H z ∂μ) hnn hl v
  change ‖⟪f,∫ z, H z ∂μ⟫_ℂ‖ ≤ 57*B + A at hu
  rw [he] at hu
  change B ≤ A
  linarith only [hu]

include ha in
theorem transfer_moment (hm : Measurable F) (h : ∀ z, ‖F z‖ ≤ C) (hA : 0 ≤ A)
    (hp : ∀ x, (∫ z, ‖⟪y.quarterVector x,F z⟫_ℂ‖^58 ∂μ) ≤ A)
    (v : UnitTorus) : (∫ z, ‖⟪y.bridgeVector v,F z⟫_ℂ‖^58 ∂μ) ≤ A :=
  Dual.transfer_vectors (y.contract_quarter hG ha) hm h hA hp v

end Critical.Trajectory.FirstContact.Contact
