import Critical.ClockWickAnchor

/-! Exterior moments recover the two angular gains in the covariance multiplier. -/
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
theorem phase (x : ℝ) (k : Grid 4) (p : Pair) (u : UnitTorus) :
    Projection.read x k (u+p.1,u+p.2) = Projection.read x k p ∧
    Projection.test x k (u+p.1,u+p.2) = Projection.test x k p := by
  simp only [Projection.test,← diagonal_read,read_shift,and_self]

omit [MeasurableSpace Z] in
theorem pin_left : Continuous left := (continuous_apply _).prodMk (continuous_apply _)
omit [MeasurableSpace Z] in
theorem pin_right : Continuous right := (continuous_apply _).prodMk (continuous_apply _)

variable (hi : Inputs V D a x) (hs : Stationary μ V x)
  {G : KineticMatrix} (hG : matrixCube G (1/8))
include hi hs hG

theorem scalar (k : Grid 4) :
    Stable.damp G k x * |firstDiff μ V k| ≤ Mean.pairCost μ V x := by
  have hh := bound hi hs (b:=Stable.damp G k x) (C:=1)
    (F := test x (twin 0 k)) (Real.exp_pos _).le (test_cont _ _)
  have he (u) (z : Ends (Fin 2)) : test x (twin 0 k) ((u+·) ∘ z) = test x (twin 0 k) z := by
    simp only [twin_read,Projection.read_zero,mul_one]
    exact (phase x k (left z) u).1
  have hu (z) : Stable.damp G k x * ‖test x (twin 0 k) (pin z)‖ ≤
      1 * uvScaledExteriorWeight (Real.exp x) 8 z := by
    rw [twin_read,Projection.read_zero,mul_one,read_norm,one_mul]
    exact (read_bound hG k x).trans (uvScaledExteriorWeight_one_le (Real.exp_pos _) _ _)
  specialize hh he hu
  rw [response hi hs,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    one_mul] at hh
  exact hh

theorem point (k : Grid 4) (he : covariance μ V 0 (-k) = covariance μ V 0 k) :
    Stable.damp G k x/(1+axisValue G k)* |firstDiff μ V k| ≤
      (allowance*radiusTime x)*Mean.pairCost μ V x := by
  have hk : 0 ≤ axisValue G k := form_nonneg hG _
  have hd : 0 ≤ Stable.damp G k x := (Real.exp_pos _).le
  have hc : Continuous (zeroTest x k) := (Projection.test_cont _ _).comp pin_left
  have ht (u) (z : Ends (Fin 2)) : zeroTest x k ((u+·) ∘ z) = zeroTest x k z :=
    (phase x k (left z) u).2
  have hu (z) : Stable.damp G k x/(1+axisValue G k)*‖zeroTest x k (pin z)‖ ≤
      (allowance*radiusTime x)*uvScaledExteriorWeight (Real.exp x) 8 z := by
    rw [mul_assoc allowance,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine (damp_test hG k x (left (pin z))).trans ?_
    rw [mul_right_comm allowance]
    exact mul_le_mul
      (by linarith only [allowance_lo,hk,mul_le_mul_of_nonneg_right allowance_lo hk])
      (spread x z (0,false) (1,true)) (add_nonneg (Mass.pos _).le (sq_nonneg _))
      (mul_nonneg (by linarith only [allowance_lo]) (by positivity))
  have hh := bound hi hs (by positivity) hc ht hu
  rwa [origin hi hs k he,Complex.norm_real,Real.norm_eq_abs] at hh

theorem angular (hx : radiusTime x ≤ 1) (k : Grid 4) (i j : Fin 4) :
    Stable.damp G k x * |secondDiff μ V k (direction i j)| ≤
      (allowance*radiusTime x)*Mean.pairCost μ V x := by
  let m := direction i j
  have hc : Continuous (secondTest x k m) := ((Projection.read_cont _ _).comp pin_left).mul
    ((Projection.test_cont _ _).comp pin_right)
  have ht (u) (z : Ends (Fin 2)) : secondTest x k m ((u+·) ∘ z) = secondTest x k m z :=
    congrArg₂ (· * ·) (phase x k (left z) u).1 (phase x m (right z) u).2
  have hu (z) : Stable.damp G k x * ‖secondTest x k m (pin z)‖ ≤
      (allowance*radiusTime x)*uvScaledExteriorWeight (Real.exp x) 8 z := by
    rw [secondTest,norm_mul,← mul_assoc,read_norm,mul_assoc allowance]
    refine (mul_le_of_le_one_left (norm_nonneg _) (read_bound hG k x)).trans ?_
    exact (Projection.test_bound _ hx (right (pin z))).trans (mul_le_mul (low i j)
      (spread x z (1,false) (0,true)) (add_nonneg (Mass.pos _).le (sq_nonneg _))
      (by linarith only [allowance_lo]))
  have hh := bound hi hs (Real.exp_pos _).le hc ht hu
  rwa [axis hi hs,Complex.norm_real,Real.norm_eq_abs] at hh

end Pin
end Critical.TwoLoop.Physical.Character
