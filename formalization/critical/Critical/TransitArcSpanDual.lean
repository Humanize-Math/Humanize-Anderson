import Critical.TransitArcLegOuterPass
import Critical.AlarmTransportSlot

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local instance arcSpanDualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcSpanDualSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.Mass Tangent.Even Stay.Source
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Ω → Op} {r t A B C : ℝ} {a : Coordinates.Kinetic}
  {x y : UnitTorus} {hr : 0 < r}


def spanTest (u : ℂ) : ℂ := (‖u‖:ℂ)^2 * conj u

theorem span_test_norm (u : ℂ) : ‖spanTest u‖ = ‖u‖^3 := by
  rw [spanTest,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    Complex.norm_conj]
  ring

theorem span_test_self (u : ℂ) : spanTest u * u = (↑(‖u‖^4) : ℂ) := by
  rw [spanTest,mul_assoc,mul_comm (conj u),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,Complex.ofReal_pow]
  ring

theorem span_young (u v : ℂ) (_ht : 0 < t) :
    t * ‖spanTest u * v‖ ≤ (3*‖u‖^4 + t^4*‖v‖^4)/4 := by
  rw [norm_mul,span_test_norm]
  have h : 0 ≤ (‖u‖-t*‖v‖)^2*((t*‖v‖+‖u‖)^2+2*‖u‖^2) := by positivity
  linarith only [h]

omit [IsProbabilityMeasure μ] in
theorem span_pair_cost {f g : Ω → ℂ} (ht : 0 < t) (hf : Integrable (fun z => ‖f z‖^4) μ)
    (hg : Bound μ 4 g A) (hi : Integrable (fun z => spanTest (f z)*g z) μ) :
    ‖∫ z, spanTest (f z)*g z ∂μ‖ ≤
      ((3*(∫ z, ‖f z‖^4 ∂μ) + (t*A)^4)/4)/t := by
  have hh := hg.mem.integrable_norm_pow (by decide : (4:ℕ) ≠ 0)
  rw [le_div_iff₀' ht]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ht.le).trans ?_
  rw [← integral_const_mul]
  have hu := integral_mono (hi.norm.const_mul t)
    (((hf.const_mul 3).add (hh.const_mul (t^4))).div_const 4) (fun z => span_young (f z) (g z) ht)
  refine hu.trans ?_
  simp only [Pi.add_apply]
  rw [integral_div,integral_add (hf.const_mul 3) (hh.const_mul (t^4)),
    integral_const_mul,integral_const_mul,mul_pow]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hg.moment (by decide)) (by positivity))) (by norm_num)

end Critical.LinearFlow.Meter
