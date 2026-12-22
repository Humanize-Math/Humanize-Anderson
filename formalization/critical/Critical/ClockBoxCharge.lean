import Critical.ClockBoxValue

/-! Removing the zero-order heat mass from the measured four-point packet. -/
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






open Quadrature


namespace FourPoint
open Triple

variable {G : KineticMatrix} {F : Grid 4 → ℝ} {t d b X w η : ℝ} {k : Grid 4}


theorem shape_bound (r : Rule G t d) (k l : Grid 4) :
    |BoxSum.shape G t k l| ≤ 216 := by
  have ha (m : Grid 4) : |Twist.heatLeg G t m| ≤ 1 :=
    cutoff_bound (arg_nonneg r.wide r.time _)
  have he (m n : Grid 4) : |Twist.heatLeg G t m*Twist.heatLeg G t n| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (ha _) (abs_nonneg _) (ha _)
  unfold BoxSum.shape BoxSum.polynomial
  apply abs_le.mpr
  rw [sq,sq,sq]
  constructor <;> linarith only [abs_le.mp (ha k),abs_le.mp (ha l),abs_le.mp (ha (k+l)),
    abs_le.mp (he k k),abs_le.mp (he l l),abs_le.mp (he (k+l) (k+l)),
    abs_le.mp (he l k),abs_le.mp (he l (k+l)),abs_le.mp (he k (k+l))]

theorem unprice {m n p W Y Q H : ℝ} (ht : 0 < t) (hd : t ≤ d)
    (hp : 0 < p) (hW : 1/2 ≤ W) (hm : 0 < m) (hm' : m ≤ 1)
    (hn : 0 < n) (hn' : n ≤ 1) (hQ : |Q| ≤ 216)
    (hb : 1000000000000*|p/W| *d ≤ H)
    (he : m*n*|Y-t^2*p^3*Q| ≤ H*t^2*p^2/100000) :
    m * |n*(p/W)*(Real.exp (-t)*Y/(t^2*p^3)-Q)| ≤ H/10000 := by
  have hW' : 0 < W := by linarith only [hW]
  have hD := ht.trans_le hd
  have hH := le_trans (by positivity) hb
  have h₀ : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₁ : |Real.exp (-t)-1| ≤ d := by
    rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
    linarith only [hd,Real.add_one_le_exp (-t)]
  have heq : n*(p/W)*(Real.exp (-t)*Y/(t^2*p^3)-Q) =
      n*(Real.exp (-t)*(Y-t^2*p^3*Q))/(W*t^2*p^2) + n*(p/W)*((Real.exp (-t)-1)*Q) := by
    field_simp; ring
  rw [heq]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hm.le).trans ?_
  rw [mul_add]
  have h₂ : m*|n*(Real.exp (-t)*(Y-t^2*p^3*Q))/(W*t^2*p^2)| ≤ H/50000 := by
    rw [abs_div,abs_of_pos (show 0 < W*t^2*p^2 by positivity),
      abs_mul,abs_of_pos hn,abs_mul,abs_of_pos (Real.exp_pos _),← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    linarith only [he,
      mul_le_of_le_one_left (show 0 ≤ m*n*|Y-t^2*p^3*Q| by positivity) h₀,
      mul_le_mul_of_nonneg_right hW (show 0 ≤ H*t^2*p^2 by positivity)]
  have h₃ : m*|n*(p/W)*((Real.exp (-t)-1)*Q)| ≤ |p/W| *d*216 := by
    refine (mul_le_of_le_one_left (abs_nonneg _) hm').trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hn,abs_mul,mul_assoc |p/W|]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hn')
      (mul_le_mul h₁ hQ (abs_nonneg _) hD.le) (by positivity) (abs_nonneg _)
  linarith only [h₂,h₃,hb,hH]

end FourPoint
end Critical.TwoLoop.Physical.Character

