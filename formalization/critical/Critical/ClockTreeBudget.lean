import Critical.ClockTreeProjection

/-! Bookkeeping for the covariance normalization and the third-order physical error. -/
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



open Quadrature

open Twist


theorem price_bound {w b e p t a c h Y R K : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1) (ht : 0 < t)
    (he : 0 ≤ e) (he₁ : e ≤ 1) (hp : 0 < p) (hc : 0 ≤ c)
    (hY : w*|Y| ≤ allowance*h*c) (hR : |R| ≤ 10000000*t^2*c)
    (hb : |b| *(allowance*h/(t*p^2)+10000000*t^2) ≤ a*t/1000000)
    (hK : K = e/(t*p^2)*Y + R) : w*|b*K| ≤ a*t*c/1000000 := by
  rw [hK,abs_mul,mul_left_comm w]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hb hc).trans_eq (by ring))
  rw [mul_assoc |b|,add_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw).trans ?_
  rw [mul_add,abs_mul,abs_of_nonneg (by positivity : 0 ≤ e/(t*p^2)),mul_left_comm w]
  refine add_le_add ?_ ((mul_le_of_le_one_left (abs_nonneg _) hw₁).trans hR)
  have he' : e/(t*p^2) ≤ 1/(t*p^2) := div_le_div_of_nonneg_right he₁ (by positivity)
  exact (mul_le_mul he' hY (mul_nonneg hw (abs_nonneg _)) (by positivity)).trans_eq (by ring)

variable {G : KineticMatrix} {H : (Legs → ℝ) → ℝ} {a₀ b d c h A : ℝ}
  {m k l j : Grid 4}

theorem projected_price (hi : Inputs V D a x) (hx : x ≤ 0) (hp : 0 < PairHeat.charge μ V)
    (z : Record.Box) (hG : z.matrix = G) (r : Rule G (radiusTime x) d)
    (hb : |b| *(allowance*h/(radiusTime x*(PairHeat.charge μ V)^2)+10000000*(radiusTime x)^2) ≤
      A*radiusTime x/1000000)
    (hh : LinearOn H) (ha : |a₀| ≤ 2) (hc : 0 ≤ c)
    (hm : axisValue G m ≤ 256*c)
    (he : H (terms (massiveLeg G (radiusTime x))) = shape (massiveLeg G (radiusTime x)) m k a₀ l)
    (hY : attenuate G x j l * |H (evaluated x (Tree.delta μ V z x x))| ≤ allowance*h*c) :
    gauss G (radiusTime x) (1/2) l * |Stable.damp G j x * b *
      (H (amplified μ V x)-model G (radiusTime x) m k a₀ l)| ≤ A*radiusTime x*c/1000000 := by
  have ht := Mass.pos x
  have hw : attenuate G x j l ≤ 1 := by
    refine mul_le_one₀ ((le_abs_self _).trans (weight r.wide j x)) (Real.exp_pos _).le ?_
    rw [gauss,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (arg_nonneg r.wide ht l)
  have hr : |shape (legMass G (radiusTime x)) m k a₀ l| ≤ 10000000*(radiusTime x)^2*c := by
    refine (price_leg r m k ha l).trans ?_
    rw [show arg G (radiusTime x) m = radiusTime x*axisValue G m from rfl]
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (radiusTime x)),
      mul_nonneg (sq_nonneg (radiusTime x)) hc]
  rw [mul_assoc (Stable.damp _ _ _),abs_mul,abs_of_pos (show 0 < Stable.damp G j x from Real.exp_pos _),
    mul_left_comm,← mul_assoc]
  exact price_bound (attenuate_pos _ _ _ _).le hw ht (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)) hp hc hY hr hb
    (projected_delta hi hx hp z hG hh he)

end Triple
end Critical.TwoLoop.Physical.Character

