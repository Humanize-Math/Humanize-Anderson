import Critical.TransitArcLoopAngle
import Critical.TransitArcLoopCancel


noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean





open Pin Return.Difference Quadrature
local notation "G" => Grid 4

def rawPair (μ : Measure Z) (V : Z → UnitTorusOperator) (k l : G) :=
  Tangent.Cubic.pair μ (fun z => Tangent.Cubic.entry (V z) k l) (fun z => Tangent.Cubic.entry (V z) l k)

def rawAngle (μ : Measure Z) (V : Z → UnitTorusOperator) (k l : G) :=
  rawPair μ V k l + rawPair μ V (-k) l - 2*rawPair μ V 0 l

variable (hi : Inputs V D a x) (hs : Stationary μ V x)
include hi hs

theorem raw_pair (k l : G) : rawPair μ V k l = (covariance μ V k l : ℂ) := by
  rw [← pair_mass hi hs,← tested_cumulant hi μ (twin k l),uvOrderedCumulant_two,
    rawPair,Tangent.Cubic.pair_swap]
  simp only [twin,Matrix.cons_val_zero,Matrix.cons_val_one,sample,
    torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,Tangent.Cubic.entry,Tangent.Cubic.pair,
    Tangent.Cubic.avg,Pi.mul_apply]

theorem raw_angle (hx : radiusTime x ≤ 1) (k : G) (i j : Fin 4) :
    Tangent.Cubic.damping (radiusTime x) k * ‖rawAngle μ V (Return.Difference.direction i j) k‖ ≤
      2*allowance*Mean.pairCost μ V x * Tangent.Cubic.weight (radiusTime x) k := by
  have he (m) : rawAngle μ V m k = -2 * (secondDiff μ V k m : ℂ) := by
    simp only [rawAngle,raw_pair hi hs,secondDiff,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_add,Complex.ofReal_ofNat]
    ring
  rw [he,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  linarith only [Pin.loop_angular hi hs hx k i j]

end Critical.TwoLoop.Physical.Character
