import Critical.AlarmEndGain

/-! From bare L¹ estimates to a uniform exponentially weighted hierarchy. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance endBareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ]
  {κ x b K N τ : ℝ}

structure BareCosts (μ : Measure Z) (V : Z → UnitTorusOperator) (x b N τ : ℝ) : Prop where
  first : cost 0 x (tensor (I := Fin 1) μ V x) ≤ budget N * small N^7
  second : cost 0 x (tensor (I := Fin 2) μ V x) ≤ budget N * (small N^7/2)
  error : cost 0 x (residualPair μ V x b) ≤
    budget N * min (small N^11+small N^7*Real.exp (-τ)) (small N^7/2)
  third : cost 0 x (tensor (I := Fin 3) μ V x) ≤ budget N * small N^15
  fourth : cost 0 x (tensor (I := Fin 4) μ V x) ≤ budget N * small N^19

structure Rough (μ : Measure Z) (V : Z → UnitTorusOperator) (x b K κ : ℝ) : Prop where
  first : cost κ x (tensor (I := Fin 1) μ V x) ≤ K
  second : cost κ x (tensor (I := Fin 2) μ V x) ≤ K
  error : cost κ x (residualPair μ V x b) ≤ K
  third : cost κ x (tensor (I := Fin 3) μ V x) ≤ K
  fourth : cost κ x (tensor (I := Fin 4) μ V x) ≤ K

theorem BareCosts.costs (d : BareCosts μ V x b N τ) (h : Inputs V D a x)
    (r : Rough μ V x b K κ) (hn : 1 ≤ N) (hm : margin N^18*K ≤ 1/4) :
    Costs μ V x b N (κ/97) τ := by
  have hp := small_pos N
  have hu := small_le hn
  have hc : small N ^ 19 / 2 ≤ small N ^ 19 := half_le_self (by positivity)
  have he : small N ^ 19 / 2 ≤ small N ^ 7 / 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_of_le_one hp.le hu (by decide)) (by norm_num)
  refine ⟨pay_small (h.tensor_cont μ) hm (hc.trans (pow_le_pow_of_le_one hp.le hu
    (by decide))) d.first r.first,pay_small (h.tensor_cont μ) hm he d.second r.second,
    pay_small ((h.tensor_cont μ).sub (continuous_const.mul (smear_cont x))) hm ?_ d.error r.error,
    pay_small (h.tensor_cont μ) hm (hc.trans (pow_le_pow_of_le_one hp.le hu (by decide)))
      d.third r.third,pay_small (h.tensor_cont μ) hm hc d.fourth r.fourth⟩
  exact le_min ((hc.trans (pow_le_pow_of_le_one hp.le hu
    (by decide : 11 ≤ 19))).trans (le_add_of_nonneg_right (by positivity))) he

end Critical.Shield.Alarm.Mass.Force
