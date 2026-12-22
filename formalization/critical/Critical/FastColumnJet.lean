import Critical.FastColumnSpectrum
import Critical.CubeTail

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastColumnJetSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastColumnJetOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

/-- The measured connector kills the constant frequency. Growth of
either column at infinity is allowed up to the displayed heat factor. -/
def JetCost (μ : Measure Ω) (X : Ω → ℝ) (F G : Ω → E₀) (t A : ℝ) : Prop :=
  ∀ k : I, k ≠ 0 →
    Real.exp (-(t/8)*frequency k)*|cycle μ X F G k| ≤ t^3*A

def jetPrice := (8192:ℝ) * Cube.heat_sum.choose

theorem jetPrice_nonneg : 0 ≤ jetPrice :=
  mul_nonneg (by norm_num) Cube.heat_sum.choose_spec.1

theorem JetCost.bound (h : JetCost μ X F G t A) (hx : MemLp X 2 μ)
    (f : FiniteColumn F) (g : FiniteColumn G)
    (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hA : 0 ≤ A) (L : Coordinates.Kinetic) :
    |cov μ X (fun z => quadratic (screenJet t a L) (F z) (G z))| ≤
      jetPrice*‖L‖*A := by
  refine finite_test (f.cycle_sum g (slopeAt_sum ht ha L) hx) fun J => ?_
  let r := t/8
  let c := 8*‖L‖*(16/t)*(t^3*A)
  have hc : 0 ≤ c := by unfold c; positivity
  have he (k : I) : |slopeAt t a L k * cycle μ X F G k| ≤
      c * Real.exp (-r*frequency k) := by
    by_cases hk : k = 0
    · simp only [hk,slopeAt,symbol_zero,corrSlope,zero_mul,zero_div,abs_zero]
      exact mul_nonneg hc (Real.exp_pos _).le
    have hh : freeHeatSymbol (t/4) (massiveFrequency 1 k) ≤
        Real.exp (-r*frequency k)*Real.exp (-r*frequency k) := by
      rw [freeHeatSymbol,← Real.exp_add,Real.exp_le_exp,
        show massiveFrequency 1 k = 1+frequency k from rfl]
      unfold r
      linarith only [ht]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (slopeAt_bound ht ha L k) (abs_nonneg _)).trans ?_
    unfold cap
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*‖L‖*(16/t))) (abs_nonneg _)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h k hk) (by positivity : 0 ≤ 8*‖L‖*(16/t))) (Real.exp_pos _).le)
    unfold r
    ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun k _ => he k)).trans ?_)
  rw [← Finset.mul_sum]
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; linarith
  refine (mul_le_mul_of_nonneg_left (Cube.heat_sum.choose_spec.2 hr hr' J) hc).trans_eq ?_
  unfold c jetPrice r
  field_simp
  ring

theorem Secure.jet_cost (h : Secure d t a M) (hu : t ≤ 1) (hA : 0 ≤ A)
    (hc : JetCost μ (ordinary d t a 0) (vector d t a 0) (vector d t a 0) t A)
    (L : Coordinates.Kinetic) :
    |2*cov μ (ordinary d t a 0) (jetEnergy d t a L)| ≤ 2*(jetPrice*‖L‖*A) := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left
    (hc.bound (h.ordinary_mem 0) (h.column 0) (h.column 0) h.positive hu h.small hA L)
    zero_le_two

end Critical.LinearFlow.Meter

