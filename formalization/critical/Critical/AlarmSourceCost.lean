import Critical.AlarmSourcePoints
import Critical.AlarmColumnFlow

/-! The derivative costs come from the localized mixed third moment
and a fourth moment with its propagated Gaussian contractions removed. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Modes ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


variable {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x b A B C J κ : ℝ}

structure SourceBounds (μ : Measure Z) (V D : Z → UnitTorusOperator)
    (a : RealAxis.HeatSymbol) (x b A B κ : ℝ) : Prop where
  third : ∀ p q, ‖twoForce μ V D x p q‖ ≤ (A / Real.exp x^4) * radial κ (Real.exp x) (p-q)
  fourth : ∀ᵐ p ∂(volume : Measure UnitTorus), ∀ q,
    ‖threeForce μ V D x q (q-p) - ((b^2:ℝ):ℂ) * changingSlot a x x p‖ ≤
      (B / Real.exp x^2) * radial κ (Real.exp x) p

namespace SourceBounds

variable (s : SourceBounds μ V D a x b A B κ) (d : SpatialCost κ C)
  (h : Observable V) (g : Observable D)
include s d h g

theorem pair (ha : 0 ≤ A) (hj : LocalizedCost x J (diagonal x))
    (he : coeff (pairDerivative μ V D x) 0 = 0) :
    |drift μ V D| ≤ C*A ∧ LocalizedCost x ((1+J)*(C*A)) (pairDerivative μ V D x) :=
  diagonal_remove (d.pair (h.two_points μ g x) ha s.third) hj he

theorem removed (hb : 0 ≤ B) :
    volumeCost (cubicSource μ V D x - ((b^2:ℝ):ℂ) • changingSlot a x x) ≤
      radiusTime x * (C*B) := by
  let w := Real.exp x
  have hw : 0 < w := Real.exp_pos _
  refine (d.l1 (A := B/w^2) hw (by positivity) ?_).trans_eq ?_
  · filter_upwards [Lp.coeFn_sub (cubicSource μ V D x) (((b^2:ℝ):ℂ) • changingSlot a x x),
      Lp.coeFn_smul ((b^2:ℝ):ℂ) (changingSlot a x x),h.three_points μ g x,s.fourth]
      with p hp hv ht h₄
    rw [hp,Pi.sub_apply,hv,Pi.smul_apply,smul_eq_mul,ht]
    let c := ((b^2:ℝ):ℂ) * changingSlot a x x p
    have hc : (∫ _ : UnitTorus, c) = c := by simp
    change ‖(∫ q, threeForce μ V D x q (q-p)) - c‖ ≤ _
    rw [← hc,← integral_sub (h.three_int μ g x p) (integrable_const c)]
    exact (norm_integral_le_of_norm_le (integrable_const (B/w^2 * radial κ w p))
      (.of_forall h₄)).trans_eq (by simp)
  · change B/w^2 * (C*w^4) = w^2*(C*B)
    field_simp
    ring

theorem cubic {G : KineticMatrix} (hG : matrixCube G (1/8)) (he : a.ω = matrixSymbol G)
    (hb : 0 ≤ B) (hd : |drift μ V D| ≤ C*A) :
    volumeCost (cubicDerivative μ V D a b x x) ≤
      radiusTime x * (C*B + 12*C*(|b| * A)) := by
  have ht := Mass.pos x
  rw [cubicDerivative,← sub_sub,sub_eq_add_neg _ (((2*b*drift μ V D:ℝ):ℂ) • slot a x x),
    ← neg_smul]
  refine (volumeCost_add_le _ _).trans ((add_le_add (s.removed d h g hb) (show _ ≤ 2*|b| * (C*A)*(6*radiusTime x) from ?_)).trans_eq ?_)
  · rw [volumeCost_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos zero_lt_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) (slot_cost a hG he x x)
      (volumeCost_pos _) (mul_nonneg (by positivity) ((abs_nonneg _).trans hd))
  · ring

end SourceBounds
end Critical.Shield.Alarm.Mass
