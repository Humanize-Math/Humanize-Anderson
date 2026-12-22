import Critical.ClockCutJoined

/-! Pointwise Fourier cost of differentiating the connected fourth moment. -/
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






def fee (μ : Measure Z) (V : Z → UnitTorusOperator) (z : Record.Box) (x : ℝ) :=
  272 * loadAt μ V 5 x / radiusTime x +
    4 * radiusTime x * loadAt μ V 1 x * loadAt μ V 4 x + 6 * splitCharge μ V z x

variable {d : ℝ} (hi : Inputs V D a x) (hs : Stationary μ V x)
    (ha : a.ω = matrixSymbol z.matrix) (h : Rule z.matrix (radiusTime x) d)
    (hg : 1/2 ≤ Real.sqrt z.matrix.det) (hx : x ≤ 0)
include hi hs ha h hg hx

theorem active_cost {p u w y : Frequencies} (hb : balanced p u w y) :
    port z.matrix x p u w y * |(active μ V D p u w y).re - factor μ V x *
      branches (gauss z.matrix (radiusTime x) 1) (heatLeg z.matrix (radiusTime x)) p u w y| ≤
      fee μ V z x := by
  let D₀ := (diagonalRate μ V a x p:ℂ)*c₄ μ V p u w y
  let A := active μ V D p u w y
  let B := apart μ V a x p u w y
  let W := port z.matrix x p u w y
  have hw : 0 ≤ W := (port_pos _ _ _ _ _ _).le
  have hp := mass_pos μ V 1 x
  have ht := Mass.pos x
  have hd : W * |D₀.re| ≤ 4 * radiusTime x * loadAt μ V 1 x * loadAt μ V 4 x := by
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hw).trans ?_
    unfold D₀
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm]
    exact mul_le_mul (drift_bound h.wide hi μ ha p) (fourth_estimate h.wide hi μ p u w y)
      (mul_nonneg hw (norm_nonneg _)) (by positivity)
  have he (f : ℝ) : A.re-f = (A-D₀-B).re + D₀.re + (B.re-f) := by
    simp only [Complex.sub_re];ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (apart_cost h.wide hi hs hx ha hb)
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hw).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hw).trans
    (all_joined hi hs ha h hg p u w y)) hd

theorem change_cost {p u w y : Frequencies} (hb : balanced p u w y) :
    port z.matrix x p u w y * |(change μ V D p u w y).re - factor μ V x *
      motion (gauss z.matrix (radiusTime x) 1) (heatLeg z.matrix (radiusTime x)) p u w y| ≤
      4*fee μ V z x := by
  have he {v s t b : Frequencies} (hh : balanced v s t b)
      (hp : port z.matrix x v s t b = port z.matrix x p u w y) :
      -fee μ V z x ≤ port z.matrix x p u w y * ((active μ V D v s t b).re - factor μ V x *
        branches (gauss z.matrix (radiusTime x) 1) (heatLeg z.matrix (radiusTime x)) v s t b) ∧
      port z.matrix x p u w y * ((active μ V D v s t b).re - factor μ V x *
        branches (gauss z.matrix (radiusTime x) 1) (heatLeg z.matrix (radiusTime x)) v s t b) ≤
        fee μ V z x := by
    have H := active_cost hi hs ha h hg hx hh
    rw [hp,← abs_of_pos (port_pos _ _ _ _ _ _),← abs_mul] at H
    exact abs_le.mp H
  have h₀ := he hb rfl
  have h₁ := he (v:=u) (s:=p) (t:=w) (b:=y) (by unfold balanced; rw [add_comm u.1,add_comm u.2];exact hb)
    (by unfold port; ring)
  have h₂ := he (v:=w) (s:=u) (t:=p) (b:=y) (by
    unfold balanced
    rw [show w.1+u.1+p.1=p.1+u.1+w.1 by abel,show w.2+u.2+p.2=p.2+u.2+w.2 by abel];exact hb)
    (by unfold port; ring)
  have h₃ := he (v:=y) (s:=u) (t:=w) (b:=p) (by
    unfold balanced
    rw [show y.1+u.1+w.1+p.1=p.1+u.1+w.1+y.1 by abel,
      show y.2+u.2+w.2+p.2=p.2+u.2+w.2+y.2 by abel];exact hb)
    (by unfold port; ring)
  simp only [change,motion,Complex.add_re]
  rw [← abs_of_pos (port_pos _ _ _ _ _ _),← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith only [h₀,h₁,h₂,h₃]

end FourPoint
end Critical.TwoLoop.Physical.Character

