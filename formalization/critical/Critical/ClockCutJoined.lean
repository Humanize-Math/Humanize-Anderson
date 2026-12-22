import Critical.ClockCutBranches

/-! The connected five-point contribution retains a free summable half-heat leg. -/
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





theorem mass_pos (μ : Measure Z) (V : Z → UnitTorusOperator) (n : ℕ) (x : ℝ) :
    0 ≤ loadAt μ V n x := integral_nonneg fun _ => norm_nonneg _

theorem attenuate (ha : a.ω = matrixSymbol G) (x : ℝ) (i : Grid 4) :
    Mass.multiplier a x i ≤ 2*radiusTime x *
      (gauss G (radiusTime x) (1/2) i * gauss G (radiusTime x) (1/2) i) := by
  rw [← half_gauss,multiplier_eq ha]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg zero_le_two (Mass.pos _).le) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Mass.pos _).le))) (Real.exp_pos _).le

theorem drift_bound (hG : matrixCube G (1/8)) (hi : Inputs V D a x)
    (μ : Measure Z) [IsProbabilityMeasure μ] (ha : a.ω = matrixSymbol G) (p : Frequencies) :
    |diagonalRate μ V a x p| ≤ 4 * radiusTime x * loadAt μ V 1 x := by
  have he (k : Grid 4) : |Mass.multiplier a x k * Projection.mode μ V k| ≤
      2*radiusTime x*loadAt μ V 1 x := by
    have hh := first_estimate hG hi μ k
    rw [shade_same] at hh
    rw [abs_mul,abs_of_pos (Mass.multiplier_pos _ _ _)]
    refine (mul_le_mul_of_nonneg_right (attenuate ha x k) (abs_nonneg _)).trans ?_
    rw [mul_assoc (2*radiusTime x),mul_assoc (gauss _ _ _ _)]
    have ht := Mass.pos x
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (half_le hG ht _)).trans hh) (mul_nonneg zero_le_two ht.le)
  exact ((abs_add_le ..).trans (add_le_add (he p.1) (he p.2))).trans_eq (by ring)

theorem one_joined (hi : Inputs V D a x) (μ : Measure Z) [IsProbabilityMeasure μ]
    (ha : a.ω = matrixSymbol G) (hG : matrixCube G (1/8)) (p u w y : Frequencies) (l : Grid 4) :
    port G x p u w y * ‖(Mass.multiplier a x l:ℂ)*c₅ μ V (p.1,l) (l,p.2) u w y‖ ≤
      (2*radiusTime x*loadAt μ V 5 x)*gauss G (radiusTime x) (1/2) l := by
  have ht := Mass.pos x
  have he := fifth_estimate hG hi μ (p.1,l) (l,p.2) u w y
  rw [shade_join] at he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Mass.multiplier_pos _ _ _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (attenuate ha x l)
    (norm_nonneg _)) (port_pos _ _ _ _ _ _).le).trans ?_
  have hw : 0 < gauss G (radiusTime x) (1/2) l := Real.exp_pos _
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*radiusTime x)) hw.le)
  unfold port
  simp only [Prod.mk.eta]
  exact le_of_eq (by ring)

theorem all_joined {d : ℝ} (hi : Inputs V D a x) (hs : Stationary μ V x)
    (ha : a.ω = matrixSymbol G) (h : Rule G (radiusTime x) d) (hg : 1/2 ≤ Real.sqrt G.det)
    (p u w y : Frequencies) :
    port G x p u w y * ‖active μ V D p u w y - (diagonalRate μ V a x p:ℂ)*c₄ μ V p u w y -
      apart μ V a x p u w y‖ ≤ 272 * loadAt μ V 5 x / radiusTime x := by
  have ht := h.time
  have he := contraction hi hs p u w y
  have hw := (port_pos G x p u w y).le
  have hg' := Triple.even_sum h
  have hn := mass_pos μ V 5 x
  rw [← he.tsum_eq]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm he.summable.norm) hw).trans ?_
  rw [← tsum_mul_left]
  refine ((he.summable.norm.mul_left _).tsum_le_tsum
    (one_joined hi μ ha h.wide p u w y) (hg'.1.mul_left (2*radiusTime x*loadAt μ V 5 x))).trans ?_
  rw [tsum_mul_left,le_div_iff₀ ht]
  have hc : radiusTime x ^ 2 * (∑' l, gauss G (radiusTime x) (1/2) l) ≤ 136 := by
    have hp : 0 ≤ ∑' l, gauss G (radiusTime x) (1/2) l := tsum_nonneg fun _ => (Real.exp_pos _).le
    have hu := hg'.2
    unfold wt at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hg (mul_nonneg (sq_nonneg (radiusTime x)) hp)]
  linarith only [mul_le_mul_of_nonneg_left hc hn]

end FourPoint
end Critical.TwoLoop.Physical.Character

