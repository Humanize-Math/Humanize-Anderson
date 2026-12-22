import Critical.ClockBinaryPin

/-! The two mixed covariance readings against the stationary remainder. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}




open Shield.Alarm.Mass.Force.Mean
namespace Diagonal
open Pin


open Return.Difference Quadrature

variable (hi : Inputs V D a x) (hs : Stationary μ V x) (hr : Mean.Preserves V) {G : KineticMatrix}
  (hG : matrixCube G (1/8))
include hi hs hG

theorem scalar (k : Grid 4) :
    Stable.damp G k x * |difference μ V k| ≤ Mean.pairCost μ V x := by
  have hh := bound hi hs (b:=Stable.damp G k x) (C:=1)
    (F := test x (slot k)) (Real.exp_pos _).le (test_cont _ _)
  have he (u) (z : Ends (Fin 2)) : test x (slot k) ((u+·) ∘ z) = test x (slot k) z := by
    simp only [read_slot]
    exact (Pin.phase x k (edge z) u).1
  have hu (z) : Stable.damp G k x * ‖test x (slot k) (pin z)‖ ≤
      1 * uvScaledExteriorWeight (Real.exp x) 8 z := by
    rw [read_slot,read_norm,one_mul]
    exact (read_bound hG k x).trans (uvScaledExteriorWeight_one_le (Real.exp_pos _) _ _)
  specialize hh he hu
  rw [response hi μ,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    one_mul] at hh
  exact hh

include hr in
theorem point (k : Grid 4) :
    Stable.damp G k x/(1+axisValue G k)* |difference μ V k| ≤
      (allowance*radiusTime x)*Mean.pairCost μ V x := by
  have hk : 0 ≤ axisValue G k := form_nonneg hG _
  have hd : 0 ≤ Stable.damp G k x := (Real.exp_pos _).le
  have hc : Continuous (flip x k) := flip_cont x k
  have ht (u) (z : Ends (Fin 2)) : flip x k ((u+·) ∘ z) = flip x k z :=
    (Pin.phase x k (edge z) u).2
  have hu (z) : Stable.damp G k x/(1+axisValue G k)*‖flip x k (pin z)‖ ≤
      (allowance*radiusTime x)*uvScaledExteriorWeight (Real.exp x) 8 z := by
    rw [mul_assoc allowance,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine (damp_test hG k x (edge (pin z))).trans ?_
    rw [mul_right_comm allowance]
    exact mul_le_mul
      (by linarith only [allowance_lo,hk,mul_le_mul_of_nonneg_right allowance_lo hk])
      (spread x z (0,false) (0,true)) (add_nonneg (Mass.pos _).le (sq_nonneg _))
      (mul_nonneg (by linarith only [allowance_lo]) (by positivity))
  have hh := bound hi hs (by positivity) hc ht hu
  rwa [origin hi μ hr k,Complex.norm_real,Real.norm_eq_abs] at hh

end Diagonal
end Critical.TwoLoop.Physical.Character
