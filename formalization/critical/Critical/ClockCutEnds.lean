import Critical.ClockCutCorrected

/-! Initial packet and insertion defects on the actual field. -/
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









theorem scale_four (x : ℝ) : scaling 4 x = radiusTime x ^ 2 := by
  change Real.exp x ^ 4 = (Real.exp x ^ 2)^2
  ring

theorem jump_cube {x y e : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (h : |x-y| ≤ e) : |x^3-y^3| ≤ 3*e := by
  have hn := hx.1
  have hm := hy.1
  have hh : x^2+x*y+y^2 ≤ 3 := by
    linarith only [mul_le_one₀ hx.2 hn hx.2,mul_le_one₀ hx.2 hm hy.2,mul_le_one₀ hy.2 hm hy.2]
  rw [show x^3-y^3=(x^2+x*y+y^2)*(x-y) by ring,abs_mul,abs_of_nonneg
    (show 0 ≤ x^2+x*y+y^2 by positivity)]
  exact mul_le_mul hh h (abs_nonneg _) (by norm_num)

theorem jump_cost {U D' : Z → UnitTorusOperator} {d e : ℝ}
    (hi : Inputs V D a x) (hj : Inputs U D' a x) (hx : x ≤ 0) (hR : Rule G (radiusTime x) d)
    (hp : PairHeat.charge μ V ≤ 1) (hq : PairHeat.charge μ U ≤ 1)
    (h₂ : rangeAt μ V U 2 x ≤ e * scaling 2 x) (h₄ : rangeAt μ V U 4 x ≤ e * scaling 4 x)
    (k l : Grid 4) :
    gate G x k l * |error μ V G x k l - error μ U G x k l| ≤ 651*e*radiusTime x^2 := by
  have hh : |PairHeat.charge μ V - PairHeat.charge μ U| ≤ e := by
    rw [show scaling 2 x = 1 from pow_zero _,mul_one] at h₂
    exact Projection.pair_charge hi hj h₂
  have hk := jump_cube ⟨ProbabilityTheory.variance_nonneg _ _,hp⟩
    ⟨ProbabilityTheory.variance_nonneg _ _,hq⟩ hh
  have he := (abs_nonneg _).trans hh
  have hv := (packet_jump hR.wide hi hj μ k l).trans (mul_le_mul_of_nonneg_left h₄
    (by norm_num : (0:ℝ) ≤ 3))
  rw [scale_four] at hv
  rw [error_eq hi hx,error_eq hj hx,
    show ∀ p q b c T R : ℝ, p-T*b*R-(q-T*c*R)=p-q-T*(b-c)*R by intros;ring]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (gate_pos _ _ _ _).le).trans ?_
  rw [mul_add]
  refine (add_le_add hv ((mul_le_of_le_one_left (abs_nonneg _) (gate_le hR.wide x k l)).trans ?_)).trans_eq
    (show 3*(e*radiusTime x^2)+radiusTime x^2*(3*e)*216 = 651*e*radiusTime x^2 by ring)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hk (sq_nonneg _)) (oriented_bound hR k l)
    (abs_nonneg _) (by positivity)

theorem initial_cost {d X H : ℝ} (hi : Inputs V D a x) (hx : x ≤ 0)
    (hR : Rule G (radiusTime x) d) (hp : PairHeat.charge μ V ≤ X)
    (h₄ : loadAt μ V 4 x ≤ H * scaling 4 x) (k l : Grid 4) :
    gate G x k l * |error μ V G x k l| ≤ (3*H+216*X^3)*radiusTime x^2 := by
  have hh : 0 ≤ PairHeat.charge μ V := ProbabilityTheory.variance_nonneg _ _
  have hx' := hh.trans hp
  have hv := (packet_cost hR.wide hi μ k l).trans (mul_le_mul_of_nonneg_left h₄
    (by norm_num : (0:ℝ) ≤ 3))
  rw [scale_four] at hv
  rw [error_eq hi hx]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (gate_pos _ _ _ _).le).trans ?_
  rw [mul_add]
  refine (add_le_add hv ((mul_le_of_le_one_left (abs_nonneg _) (gate_le hR.wide x k l)).trans ?_)).trans_eq
    (show 3*(H*radiusTime x^2)+radiusTime x^2*X^3*216 = (3*H+216*X^3)*radiusTime x^2 by ring)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ radiusTime x^2 * PairHeat.charge μ V^3 by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hp 3) (sq_nonneg _))
    (oriented_bound hR k l) (abs_nonneg _) (by positivity)

end FourPoint
end Critical.TwoLoop.Physical.Character

