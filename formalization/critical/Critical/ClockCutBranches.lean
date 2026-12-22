import Critical.ClockCutBranch

/-! All six choices of the isolated covariance in one differentiated slot. -/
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




theorem price_six {u v w y j k s t f g h i C B W : ℝ} (hw : 0 ≤ W)
    (h₁ : W*|u-C*s| ≤ B) (h₂ : W*|v-C*t| ≤ B) (h₃ : W*|w-C*f| ≤ B)
    (h₄ : W*|y-C*g| ≤ B) (h₅ : W*|j-C*h| ≤ B) (h₆ : W*|k-C*i| ≤ B) :
    W*|u+v+w+y+j+k-C*(s+t+f+g+h+i)| ≤ 6*B := by
  rw [← abs_of_nonneg hw,← abs_mul] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,
    abs_le.mp h₄,abs_le.mp h₅,abs_le.mp h₆]

theorem apart_cost (hG : matrixCube z.matrix (1/8)) (hi : Inputs V D a x) (hs : Stationary μ V x)
    (hx : x ≤ 0) (ha : a.ω = matrixSymbol z.matrix)
    {p u w y : Frequencies} (h : balanced p u w y) :
    port z.matrix x p u w y * |(apart μ V a x p u w y).re - factor μ V x *
      branches (gauss z.matrix (radiusTime x) 1) (heatLeg z.matrix (radiusTime x)) p u w y| ≤
      6 * splitCharge μ V z x := by
  have hw : balanced p w u y := by unfold balanced; rw [add_right_comm p.1 w.1,add_right_comm p.2 w.2];exact h
  have hy : balanced p y u w := by
    unfold balanced;rw [add_right_comm p.1 y.1,add_right_comm p.2 y.2,
      add_right_comm _ y.1,add_right_comm _ y.2];exact h
  have eh : port z.matrix x p w u y = port z.matrix x p u w y := by unfold port;ring
  have ei : port z.matrix x p y u w = port z.matrix x p u w y := by unfold port;ring
  have Lw := price_L hG hi hs hx ha hw
  have Ly := price_L hG hi hs hx ha hy
  have Rw := price_R hG hi hs hx ha hw
  have Ry := price_R hG hi hs hx ha hy
  rw [eh] at Lw Rw
  rw [ei] at Ly Ry
  simp only [apart,branches,Complex.add_re]
  exact price_six (port_pos _ _ _ _ _ _).le (price_L hG hi hs hx ha h)
    Lw Ly (price_R hG hi hs hx ha h) Rw Ry

end FourPoint
end Critical.TwoLoop.Physical.Character

