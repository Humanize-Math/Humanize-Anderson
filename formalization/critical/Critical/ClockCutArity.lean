import Critical.ClockCutWeight

/-! Evaluation of the four individual arities of the connected expansion. -/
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





namespace FourPoint
open Quadrature


variable {G : KineticMatrix}

theorem first_estimate (hG : matrixCube G (1/8)) (hi : Inputs V D a x) (μ : Measure Z)
    [IsProbabilityMeasure μ] (k : Grid 4) :
    shade G x (k,k) * |Projection.mode μ V k| ≤ loadAt μ V 1 x := by
  have hh := tensor_bound hG hi μ ![(k,k)]
  rw [weight,Fin.prod_univ_one,uvOrderedCumulant_fin_one] at hh
  rw [← Real.norm_eq_abs,← Complex.norm_real,← diagonal hi]
  exact hh

theorem third_estimate (hG : matrixCube G (1/8)) (hi : Inputs V D a x) (μ : Measure Z)
    [IsProbabilityMeasure μ] (p u w : Frequencies) :
    shade G x p*shade G x u*shade G x w *
      ‖c₃ μ V p u w‖ ≤ loadAt μ V 3 x := by
  have hh := tensor_bound hG hi μ ![p,u,w]
  have he (T : Z → UnitTorusOperator) : (fun i => sample T (![p,u,w] i)) =
      ![sample T p,sample T u,sample T w] := by
    funext i; fin_cases i <;> rfl
  rw [he,weight] at hh
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one,
    Matrix.cons_val_zero,Matrix.cons_val_succ,mul_assoc] at hh
  simp only [mul_assoc]
  exact hh

theorem fourth_estimate (hG : matrixCube G (1/8)) (hi : Inputs V D a x) (μ : Measure Z)
    [IsProbabilityMeasure μ] (p u w y : Frequencies) :
    shade G x p*shade G x u*shade G x w*shade G x y *
      ‖c₄ μ V p u w y‖ ≤ loadAt μ V 4 x := by
  have hh := tensor_bound hG hi μ ![p,u,w,y]
  have he (T : Z → UnitTorusOperator) : (fun i => sample T (![p,u,w,y] i)) =
      ![sample T p,sample T u,sample T w,sample T y] := by
    funext i; fin_cases i <;> rfl
  rw [he,weight] at hh
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one,
    Matrix.cons_val_zero,Matrix.cons_val_succ,mul_assoc] at hh
  simp only [mul_assoc]
  exact hh

theorem fifth_estimate (hG : matrixCube G (1/8)) (hi : Inputs V D a x) (μ : Measure Z)
    [IsProbabilityMeasure μ] (p u w y v : Frequencies) :
    shade G x p*shade G x u*shade G x w*shade G x y*shade G x v *
      ‖c₅ μ V p u w y v‖ ≤ loadAt μ V 5 x := by
  have hh := tensor_bound hG hi μ ![p,u,w,y,v]
  have he (T : Z → UnitTorusOperator) : (fun i => sample T (![p,u,w,y,v] i)) =
      ![sample T p,sample T u,sample T w,sample T y,sample T v] := by
    funext i; fin_cases i <;> rfl
  rw [he,weight] at hh
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one,
    Matrix.cons_val_zero,Matrix.cons_val_succ,mul_assoc] at hh
  simp only [mul_assoc]
  exact hh

theorem jump_estimate (hG : matrixCube G (1/8)) (hi : Inputs V D a x) 
    {U D' : Z → UnitTorusOperator} (hj : Inputs U D' a x) (μ : Measure Z)
    [IsProbabilityMeasure μ] (p u w y : Frequencies) :
    shade G x p*shade G x u*shade G x w*shade G x y *
      ‖c₄ μ V p u w y - c₄ μ U p u w y‖ ≤ rangeAt μ V U 4 x := by
  have hh := tensor_jump hG hi hj μ ![p,u,w,y]
  have he (T : Z → UnitTorusOperator) : (fun i => sample T (![p,u,w,y] i)) =
      ![sample T p,sample T u,sample T w,sample T y] := by
    funext i; fin_cases i <;> rfl
  rw [he,he,weight] at hh
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one,
    Matrix.cons_val_zero,Matrix.cons_val_succ,mul_assoc] at hh
  simp only [mul_assoc]
  exact hh

end FourPoint
end Critical.TwoLoop.Physical.Character

