import Critical.AlarmEndHigher
import Critical.AlarmEndPhysical
import Critical.AlarmForceBudget

/-! Scale-normalized endpoint norms along the truncated evolution.
The power margin is absorbed uniformly over all smooth intervals. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance endWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ]
  {n : ℕ} {κ x J A b B N τ : ℝ}

def allowance (N : ℝ) := Real.sqrt (small N)

theorem allowance_zero : Tendsto allowance atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using small_tendsto.sqrt

def cost (κ x : ℝ) (C : Ends (Fin n) → ℂ) :=
  (∫ z, weighed κ (Real.exp x) C z)*(Real.exp x)^4/(Real.exp x)^(2*n)

structure Costs (μ : Measure Z) (V : Z → UnitTorusOperator) (x b N κ τ : ℝ) : Prop where
  first : cost κ x (tensor (I := Fin 1) μ V x) ≤ allowance N * small N^7
  second : cost κ x (tensor (I := Fin 2) μ V x) ≤ allowance N * (small N^7/2)
  error : cost κ x (residualPair μ V x b) ≤
    allowance N * min (small N^11+small N^7*Real.exp (-τ)) (small N^7/2)
  third : cost κ x (tensor (I := Fin 3) μ V x) ≤ allowance N * small N^15
  fourth : cost κ x (tensor (I := Fin 4) μ V x) ≤ allowance N * small N^19

theorem bill_of_cost {C : Ends (Fin n) → ℂ} (hc : Continuous C)
    (hs : ∀ a z, C (fun i => z i+a) = C z) (hj : 0 ≤ J) (hb : 0 ≤ B)
    (hN : A^4*J*allowance N ≤ 1) (hu : cost κ x C ≤ allowance N * B) :
    Bill κ x J A B C := by
  let W := ∫ z, weighed κ (Real.exp x) C z
  have hw : 0 ≤ W := integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have he : W*(Real.exp x)^4 ≤ allowance N * B * (Real.exp x)^(2*n) :=
    (div_le_iff₀ (by positivity)).mp hu
  refine ⟨W,hw,⟨hc,hs,le_rfl⟩,?_⟩
  calc
    _ = A^4*J*(W*(Real.exp x)^4) := by ring
    _ ≤ A^4*J*(allowance N * B * (Real.exp x)^(2*n)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = A^4*J*allowance N * (B*(Real.exp x)^(2*n)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hN

theorem Costs.hierarchy (d : Costs μ V x b N κ τ) (h : Inputs V D a x)
    (hs : Stationary μ V x) (hh : HeatBound x κ A) (hj : SpatialCost κ J)
    (hN : A^4*J*allowance N ≤ 1) :
    Hierarchy μ V x b N κ τ := by
  have hu := small_pos N
  refine EndpointBounds.arity ?_ h
  refine ⟨J,A,hh,hj,?_,?_,?_,?_,?_⟩
  · exact bill_of_cost (h.tensor_cont μ) (hs 1) hj.bound (by positivity) hN d.first
  · exact bill_of_cost (h.tensor_cont μ) (hs 2) hj.bound (by positivity) hN d.second
  · refine bill_of_cost ((h.tensor_cont μ).sub (continuous_const.mul (smear_cont x)))
      ?_ hj.bound (by positivity) hN d.error
    intro u z
    rw [residualPair,residualPair,hs,smear_shift]
  · exact bill_of_cost (h.tensor_cont μ) (hs 3) hj.bound (by positivity) hN d.third
  · exact bill_of_cost (h.tensor_cont μ) (hs 4) hj.bound (by positivity) hN d.fourth

end Critical.Shield.Alarm.Mass.Force
