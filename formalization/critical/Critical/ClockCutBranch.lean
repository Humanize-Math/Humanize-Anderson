import Critical.ClockCutSplitCost

/-! Cost of the six possible disconnected cuts of one active slot. -/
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


open Shield.Alarm.Mass.Force.Mean PairPath

open Triple Twist
variable {z : Record.Box} {t : ℝ}



def balanced (p u w y : Frequencies) :=
  p.1 + u.1 + w.1 + y.1 = p.2 + u.2 + w.2 + y.2

def port (G : KineticMatrix) (x : ℝ) (p u w y : Frequencies) :=
  shade G x p * shade G x u * shade G x w * shade G x y

theorem port_pos (G : KineticMatrix) (x : ℝ) (p u w y : Frequencies) :
    0 < port G x p u w y := mul_pos (mul_pos (mul_pos (shade_pos _ _ _)
      (shade_pos _ _ _)) (shade_pos _ _ _)) (shade_pos _ _ _)

def splitCharge (μ : Measure Z) (V : Z → UnitTorusOperator) (z : Record.Box) (x : ℝ) :=
  2*radiusTime x * (PairPath.defect μ V x * loadAt μ V 3 x +
    |PairHeat.charge μ V| * remainder μ V z x)

def factor (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  2*radiusTime x^2*(PairHeat.charge μ V)^3

variable (hG : matrixCube z.matrix (1/8)) (hi : Inputs V D a x) (hs : Stationary μ V x)
    (hx : x ≤ 0) (ha : a.ω = matrixSymbol z.matrix)
include hG hi hs hx ha

theorem price_L {p u w y : Frequencies} (h : balanced p u w y) :
    port z.matrix x p u w y * |(left μ V a x p u w y).re - factor μ V x *
      branchL (gauss z.matrix (radiusTime x) 1) (heatLeg z.matrix (radiusTime x)) p u w y| ≤
      splitCharge μ V z x := by
  let l := splitL p u
  have hc : (p.1,l).1 + u.1 = (p.1,l).2 + u.2 := by simp only [l,splitL];abel
  have hd : conserved ![(l,p.2),w,y] := by
    change (l,p.2).1 + w.1 + y.1 = (l,p.2).2 + w.2 + y.2
    unfold balanced at h
    have hh := sub_eq_zero.mpr h
    apply sub_eq_zero.mp
    refine Eq.trans ?_ hh
    simp only [l,splitL]
    abel
  have he : gauss z.matrix (radiusTime x) (1/2) l * port z.matrix x p u w y =
      shade z.matrix x (p.1,l) * shade z.matrix x u *
        (shade z.matrix x (l,p.2) * shade z.matrix x w * shade z.matrix x y) := by
    have he' := shade_join z.matrix x p.1 p.2 l
    change shade z.matrix x (p.1,l) * shade z.matrix x (l,p.2) =
      gauss z.matrix (radiusTime x) (1/2) l * shade z.matrix x p at he'
    unfold port
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← he']
    ring
  have ht := Mass.pos x
  simp only [left,branchL,multiplier_eq ha,half_gauss]
  exact split_cost ht (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
    (Real.exp_pos _) (half_le hG ht l) (port_pos _ _ _ _ _ _).le
    (mul_nonneg (shade_pos _ _ _).le (shade_pos _ _ _).le)
    (mul_le_one₀ (shade_le hG _ _) (shade_pos _ _ _).le (shade_le hG _ _))
    (mul_nonneg (mul_nonneg (shade_pos _ _ _).le (shade_pos _ _ _).le)
      (shade_pos _ _ _).le) he
    (second_estimate hG hi hs _ _ hc)
    (third_estimate hG hi μ _ _ _)
    (third_cost hG hi hx μ _ _ _ hd)

theorem price_R {p u w y : Frequencies} (h : balanced p u w y) :
    port z.matrix x p u w y * |(right μ V a x p u w y).re - factor μ V x *
      branchR (gauss z.matrix (radiusTime x) 1) (heatLeg z.matrix (radiusTime x)) p u w y| ≤
      splitCharge μ V z x := by
  let l := splitR p u
  have hc : (l,p.2).1 + u.1 = (l,p.2).2 + u.2 := by simp only [l,splitR];abel
  have hd : conserved ![(p.1,l),w,y] := by
    change (p.1,l).1 + w.1 + y.1 = (p.1,l).2 + w.2 + y.2
    unfold balanced at h
    have hh := sub_eq_zero.mpr h
    apply sub_eq_zero.mp
    refine Eq.trans ?_ hh
    simp only [l,splitR]
    abel
  have he : gauss z.matrix (radiusTime x) (1/2) l * port z.matrix x p u w y =
      shade z.matrix x (l,p.2) * shade z.matrix x u *
        (shade z.matrix x (p.1,l) * shade z.matrix x w * shade z.matrix x y) := by
    have he' := shade_join z.matrix x p.1 p.2 l
    change shade z.matrix x (p.1,l) * shade z.matrix x (l,p.2) =
      gauss z.matrix (radiusTime x) (1/2) l * shade z.matrix x p at he'
    unfold port
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← he']
    ring
  have ht := Mass.pos x
  simp only [right,branchR,multiplier_eq ha,half_gauss]
  exact split_cost ht (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
    (Real.exp_pos _) (half_le hG ht l) (port_pos _ _ _ _ _ _).le
    (mul_nonneg (shade_pos _ _ _).le (shade_pos _ _ _).le)
    (mul_le_one₀ (shade_le hG _ _) (shade_pos _ _ _).le (shade_le hG _ _))
    (mul_nonneg (mul_nonneg (shade_pos _ _ _).le (shade_pos _ _ _).le)
      (shade_pos _ _ _).le) he
    (second_estimate hG hi hs _ _ hc)
    (third_estimate hG hi μ _ _ _)
    (third_cost hG hi hx μ _ _ _ hd)

end FourPoint
end Critical.TwoLoop.Physical.Character

