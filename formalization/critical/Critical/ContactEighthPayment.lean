import Critical.ContactEighthDual
import Critical.ContactEighthCenter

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


variable (Q : ProbabilityMeasure Ω) {C g : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖y.b.V z‖ ≤ C)

local notation "ν₀" => (Q : Measure Ω)

def EighthMoment (g : ℝ) :=
  ∀ x v, (∫ z, ((Real.sqrt y.S)^6*
    ‖physicalHeatSmoothedKernel y.eighth (y.field z) (x,v)‖)^58 ∂ν₀) ≤
      (Source.factor g*g/4)^58

include ha hc h in
theorem eighth_payment (hp : y.EighthMoment Q g) :
    y.ReducedPoint Q (le_refl (1/4:ℝ)) g := by
  let w := Real.sqrt y.S
  have hw : 0 < w := Real.sqrt_pos.mpr y.positive
  have he : w^2 = y.S := Real.sq_sqrt y.positive.le
  let A := Source.factor g*g
  have hh (x v : UnitTorus) :
      (∫ z, ‖physicalHeatSmoothedKernel y.eighth (y.field z) (x,v)‖^58 ∂ν₀) ≤ (A/4/w^6)^58 := by
    rw [div_pow (A/4),le_div_iff₀' (by positivity)]
    have hf := hp x v
    simp_rw [mul_pow ((Real.sqrt y.S)^6),integral_const_mul] at hf
    exact hf
  intro v
  unfold originDensity kernelAverage
  refine Dual.center_power (y.raw_integrable_power hc h Q 0 v) ?_
  have ht := y.eighth_pair hG ha hc h Q (show 0 ≤ (A/4/w^6)^58 from
    Even.pow_nonneg (by decide : Even 58) _) hh 0 v
  simp_rw [y.quarter_field,norm_mul,Complex.norm_real,Real.norm_of_nonneg y.positive.le,
    mul_pow y.S,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ht (pow_nonneg y.positive.le 58)).trans_eq ?_
  rw [← mul_pow]
  change (y.S*(A/4/w^6))^58 = (A/w^4/4)^58
  congr 1
  rw [← he]
  field_simp
  ring

end Critical.Trajectory.FirstContact.Contact
