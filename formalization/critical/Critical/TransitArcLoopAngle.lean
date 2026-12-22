import Critical.ClockWickAngle
import Critical.TangentThirdDamping

/-! The exterior moment estimate with exactly the heat allowed on each external leg. -/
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



namespace Pin



open Return.Difference Quadrature




omit [MeasurableSpace Z] in
theorem loop_weight (k : Grid 4) (x : ℝ) :
    radiusTime x * (Tangent.Cubic.damping (radiusTime x) k * Real.exp (Projection.rate k * radiusTime x)) ≤
      Tangent.Cubic.weight (radiusTime x) k := by
  let s := radiusTime x
  have hp : 0 < s := Mass.pos x
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  rw [Tangent.Cubic.damping,matrixSymbol_one,← Real.exp_add,Projection.rate]
  change s * Real.exp (-(s/16) * (1+frequency k) + frequency k/8*s) ≤
    s*(1+s*frequency k)*Real.exp (s/16*frequency k)
  exact mul_le_mul (le_mul_of_one_le_right hp.le
    (le_add_of_nonneg_right (by positivity))) (Real.exp_le_exp.mpr (by linarith only [hp]))
      (Real.exp_pos _).le (by positivity)

variable (hi : Inputs V D a x) (hs : Stationary μ V x)
include hi hs

theorem loop_angular (hx : radiusTime x ≤ 1) (k : Grid 4) (i j : Fin 4) :
    Tangent.Cubic.damping (radiusTime x) k * |secondDiff μ V k (direction i j)| ≤
      allowance*Mean.pairCost μ V x * Tangent.Cubic.weight (radiusTime x) k := by
  let d := Real.exp (-(Projection.rate k*radiusTime x))
  let m := direction i j
  have hc : Continuous (secondTest x k m) := ((Projection.read_cont _ _).comp pin_left).mul
    ((Projection.test_cont _ _).comp pin_right)
  have ht (u) (z : Ends (Fin 2)) : secondTest x k m ((u+·) ∘ z) = secondTest x k m z :=
    congrArg₂ (· * ·) (phase x k (left z) u).1 (phase x m (right z) u).2
  have hu (z) : d * ‖secondTest x k m (pin z)‖ ≤
      (allowance*radiusTime x)*uvScaledExteriorWeight (Real.exp x) 8 z := by
    rw [secondTest,norm_mul,← mul_assoc,read_norm,mul_assoc allowance]
    refine (mul_le_of_le_one_left (norm_nonneg _) (show d * Real.exp (Projection.rate k * radiusTime x) ≤ 1 by unfold d; rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])).trans ?_
    exact (Projection.test_bound _ hx (right (pin z))).trans (mul_le_mul (low i j)
      (spread x z (1,false) (0,true)) (add_nonneg (Mass.pos _).le (sq_nonneg _))
      (by linarith only [allowance_lo]))
  have hh := bound hi hs (show 0 ≤ d from (Real.exp_pos _).le) hc ht hu
  rw [axis hi hs,Complex.norm_real,Real.norm_eq_abs] at hh
  have hp := Mass.pos x
  have hn : 0 ≤ allowance*Mean.pairCost μ V x := by
    have hu := (mul_nonneg (show 0 ≤ d from (Real.exp_pos _).le) (abs_nonneg _)).trans hh
    rw [mul_right_comm] at hu
    exact nonneg_of_mul_nonneg_left hu hp
  have hd := Tangent.Cubic.damping_pos (radiusTime x) k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (loop_weight k x) hn)
  have he := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ Tangent.Cubic.damping (radiusTime x) k * Real.exp (Projection.rate k * radiusTime x) by positivity)
  rw [mul_right_comm allowance, mul_assoc (allowance * _)] at he
  refine le_trans (le_of_eq ?_) he
  rw [show d = (Real.exp (Projection.rate k*radiusTime x))⁻¹ from Real.exp_neg _]
  have hr := Real.exp_pos (Projection.rate k*radiusTime x)
  field_simp
  unfold m
  ring

end Pin
end Critical.TwoLoop.Physical.Character
