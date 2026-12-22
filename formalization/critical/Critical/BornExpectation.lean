import Critical.BornBudget
import Critical.StayMoment

/-! A fourth-order scalar estimate from three vector energies,
with no statistical independence between the terms. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornExpectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

namespace Born


open Stay
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X V W : Ω → UnitTorusL2} {F : Ω → ℂ} {A J D t B C x v w : ℝ}

theorem bill_integral (ha : 0 < A) (hj : 0 ≤ J) (hd : 0 ≤ D) (ht : 0 < t)
    (hi : Integrable F μ) (hx : Second μ X x) (hv : Second μ V v) (hw : Second μ W w)
    (he : ∀ z, t*‖F z‖ ≤ bill A J D (‖X z‖^2) (‖V z‖^2) (‖W z‖^2)) :
    t*‖∫ z, F z ∂μ‖ ≤ bill A J D x v w := by
  let c := (1+6*D*J^2)*A^2
  let a := 1/A^2+3*D
  let b := A^2+J*A+6*D*J^2*A^2
  let M := (integrable_const (μ := μ) c).add (hx.integrable.const_mul a)
  let N := M.add (hv.integrable.const_mul b)
  have hh := integral_mono (hi.norm.const_mul t) (N.add (hw.integrable.const_mul (3*D))) he
  simp only [Pi.add_apply,integral_const_mul] at hh
  erw [integral_add N (hw.integrable.const_mul _),
    integral_add M (hv.integrable.const_mul _),
    integral_add (integrable_const c) (hx.integrable.const_mul _)] at hh
  simp only [integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ht.le).trans
    (hh.trans ?_)
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hx.bound (show 0 ≤ a by unfold a;positivity)))
    (mul_le_mul_of_nonneg_left hv.bound (show 0 ≤ b by unfold b;positivity)))
    (mul_le_mul_of_nonneg_left hw.bound (by positivity))

def price (J D B C : ℝ) :=
  (1+6*D*J^2)+(1+3*D)+(1+J+6*D*J^2)*B+3*D*C

theorem bill_bound (ha : 0 < A) (hu : A ≤ 1) (hd : 0 ≤ D) (hb : 0 ≤ B) :
    bill A J D (A^4) (B*A) (C*A^2) ≤ price J D B C*A^2 := by
  have he : 1/A^2*A^4 = A^2 := by field_simp;ring
  have hs : A^2 ≤ 1 := pow_le_one₀ ha.le hu
  unfold bill price
  rw [add_mul (1/A^2),he]
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ D*A^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ B*A^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ D*J^2*B*A^2 by positivity)
  linarith only [h₁,h₂,h₃]

end Born
end Critical.Trajectory.FirstContact
