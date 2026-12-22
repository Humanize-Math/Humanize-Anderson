import Critical.ClockTreeChannels
import Critical.ShortCubicDelta

/-! Testing the physical third-order remainder against angular Fourier data. -/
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



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple



open Quadrature

open Twist


def value (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Legs) :=
  (c₃ μ V (k 0) (k 1) (k 2)).re

def evaluated (x : ℝ) (F : Vertices → ℂ) (k : Legs) :=
  (∫ u, test x k u * F u).re

theorem value_tensor (hi : Inputs V D a x) (μ : Measure Z) [IsProbabilityMeasure μ] (k : Legs) :
    evaluated x (tensor μ V x) k = value μ V k := by
  rw [evaluated,← tested_cumulant hi μ k]
  have he : (fun i => sample V (k i)) = ![sample V (k 0),sample V (k 1),sample V (k 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rfl

theorem value_reflect (hi : Inputs V D a x) (hr : Preserves V)
    (μ : Measure Z) [IsProbabilityMeasure μ] (k : Legs) :
    value μ V (-k) = value μ V k := by
  have he (m : Frequencies) (z : Z) : sample V (-m) z = conj (sample V m z) := by
    have hh := inner_unitTorusL2Conjugation (torusOperatorMode 1 m.1) (V z (torusOperatorMode 1 m.2))
    rw [hr z,unitTorusL2Conjugation_mode,unitTorusL2Conjugation_mode] at hh
    exact hh
  have hu (m : Frequencies) (z : Z) : centered μ V (-m) z = conj (centered μ V m z) := by
    simp only [centered,average,he,integral_conj,map_sub]
  simp only [value,third_center hi,Pi.neg_apply,hu,← map_mul,integral_conj,Complex.conj_re]

theorem delta_cont_at (hi : Inputs V D a x) (μ : Measure Z) [IsProbabilityMeasure μ]
    (z : Record.Box) : Continuous (Tree.delta μ V z x x) :=
  (hi.tensor_cont (I := Fin 3) μ).sub ((show Continuous (fun _p : Vertices => (Tree.scalar μ V)^2) from continuous_const).mul
    (table_cont (X := fun _ : Vertices => Mass.green (HeatVectors.a z) (radiusTime x)) (p := fun u => u) continuous_const continuous_id x))

theorem delta_read (hi : Inputs V D a x) (hx : x ≤ 0) (μ : Measure Z) [IsProbabilityMeasure μ]
    (z : Record.Box) (k : Legs) (hk : conserved k) :
    evaluated x (Tree.delta μ V z x x) k =
      value μ V k - radiusTime x*(PairHeat.charge μ V)^2*terms (massiveLeg z.matrix (radiusTime x)) k := by
  letI : BorelSpace Vertices := ends_borel
  have hc : Continuous (output (HeatVectors.a z) x x) :=
    table_cont (X := fun _ : Vertices => Mass.green (HeatVectors.a z) (radiusTime x)) (p := fun u => u) continuous_const continuous_id x
  have he (p : Vertices) : test x k p * Tree.delta μ V z x x p =
      test x k p * tensor μ V x p -
        ((PairHeat.charge μ V : ℂ)^2)*(test x k p * output (HeatVectors.a z) x x p) := by
    rw [Tree.delta,scalar_eq μ hi hx]
    ring
  rw [← value_tensor hi μ k]
  simp only [evaluated,he]
  rw [integral_sub (test_int hi μ k)
      ((((test_cont x k).mul hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _),
      integral_const_mul,output_test z x k hk]
  simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re]
  ring

theorem delta_even (hi : Inputs V D a x) (hx : x ≤ 0) (hr : Preserves V)
    (μ : Measure Z) [IsProbabilityMeasure μ] (z : Record.Box) (k : Legs) (hk : conserved k) :
    evaluated x (Tree.delta μ V z x x) (-k) = evaluated x (Tree.delta μ V z x x) k := by
  have hh : conserved (-k) := by
    unfold conserved
    simp only [Pi.neg_apply,Prod.fst_neg,Prod.snd_neg,← neg_add]
    exact congrArg Neg.neg hk
  have hm (q i : Fin 3) : momentum (-k) q i = -momentum k q i := by
    simp only [momentum,Pi.neg_apply,Prod.fst_neg,Prod.snd_neg]
    abel
  rw [delta_read hi hx μ z (-k) hh,delta_read hi hx μ z k hk,value_reflect hi hr]
  simp only [terms,hm,massiveLeg,arg_neg]

end Triple
end Critical.TwoLoop.Physical.Character

