import Critical.ClockTreeRows

/-! Momentum conservation at each of the six branches. -/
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



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple


theorem mode_plus (k l : Grid 4) (x : UnitTorus) :
    torusOperatorModeFn 1 (k+l) x = torusOperatorModeFn 1 k x * torusOperatorModeFn 1 l x := by
  simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,Pi.add_apply,
    fourier_add,Finset.prod_mul_distrib]

def conserved (k : Legs) :=
  (k 0).1 + (k 1).1 + (k 2).1 = (k 0).2 + (k 1).2 + (k 2).2

def momentum (k : Legs) (q i : Fin 3) := (k q).1 + (k i).1 - (k i).2

def paired (k : Grid 4) (s : Pair) :=
  conj (torusOperatorModeFn 1 k s.1) * torusOperatorModeFn 1 k s.2

private theorem branch_eq (k : Legs) (q i j : Fin 3)
    (hh : (q = 0 ∧ i = 1 ∧ j = 2) ∨ (q = 0 ∧ i = 2 ∧ j = 1) ∨
      (q = 1 ∧ i = 0 ∧ j = 2) ∨ (q = 1 ∧ i = 2 ∧ j = 0) ∨
      (q = 2 ∧ i = 0 ∧ j = 1) ∨ (q = 2 ∧ i = 1 ∧ j = 0))
    (s : Pair) (h : conserved k) :
    tipMode k (coloring s q i) = paired (momentum k q i) s := by
  have he : momentum k q i = (k q).2 + (k j).2 - (k j).1 := by
    unfold conserved at h
    unfold momentum
    rcases hh with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      rw [← sub_eq_zero] <;> convert sub_eq_zero.mpr h using 1 <;> abel
  rw [paired,show torusOperatorModeFn 1 (momentum k q i) s.2 =
    torusOperatorModeFn 1 ((k q).2 + (k j).2 - (k j).1) s.2 by rw [he]]
  simp only [momentum,sub_eq_add_neg,mode_plus,torusOperatorModeFn_unit_neg,map_mul,starRingEnd_self_apply]
  rcases hh with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [tipMode,Fin.prod_univ_three,coloring] <;> ring

theorem six_modes (x : ℝ) (k : Legs) (h : conserved k) (s : Pair) :
    (∫ u, test x k u * sumPattern x u s) =
      six (fun q i _ => paired (momentum k q i) s) := by
  rw [sum_mode,six,six]
  rw [branch_eq k 0 1 2 (by decide) s h,branch_eq k 0 2 1 (by decide) s h,
    branch_eq k 1 0 2 (by decide) s h,branch_eq k 1 2 0 (by decide) s h,
    branch_eq k 2 0 1 (by decide) s h,branch_eq k 2 1 0 (by decide) s h]

end Triple
end Critical.TwoLoop.Physical.Character

