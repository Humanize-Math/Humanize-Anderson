import Critical.AlarmForceWick

/-! Marked two- and three-point terms are bounded separately in the
physical variables, subtracting only explicit pair contractions. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


namespace Force
variable {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


def expense (a : RealAxis.HeatSymbol) (x : ℝ) (F : Pair → ℂ) :=
  ∫ y, ‖kernel a x y‖ * ‖F y‖

def side (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ)
    (p q : UnitTorus) (y : Pair) :=
  covariance μ (fun z => split V x (H x p) z y) (fun z => conj (evaluation μ V x z q))

def outerError (μ : Measure Z) (V : Z → UnitTorusOperator) (x b : ℝ)
    (p q : UnitTorus) (y : Pair) :=
  covariance μ (fun z => split V x (H x p) z y)
    (fun z => (centeredMode μ V z:ℂ) * conj (evaluation μ V x z q)) - edgeWick x b p q y

def innerError (μ : Measure Z) (V : Z → UnitTorusOperator) (x b : ℝ)
    (p q : UnitTorus) (y : Pair) :=
  covariance μ (fun z => split V x unitVector z y)
    (fun z => evaluation μ V x z p * conj (evaluation μ V x z q)) - midWick x b p q y

namespace Inputs
variable (h : Inputs V D a x)

theorem side_le (μ : Measure Z) (V : Z → UnitTorusOperator)
    (a : RealAxis.HeatSymbol) (x : ℝ) (p q : UnitTorus) :
    ‖single μ V a x p q‖ ≤ expense a x (side μ V x p q) := by
  rw [single,charge]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [expense,side,norm_mul]

include h

theorem error_le (μ : Measure Z) [IsProbabilityMeasure μ]
    (u : UnitTorusL2) {X : Z → ℂ} {M : ℝ} (hx : CBound X M)
    (W : Pair → ℂ) (hi : Integrable (fun y => kernel a x y * W y) volume) :
    ‖charge μ V a x u X - ∫ y, kernel a x y * W y‖ ≤
      expense a x (fun y => covariance μ (fun z => Force.split V x u z y) X - W y) := by
  rw [charge,← integral_sub (h.charge_int μ u hx) hi]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [expense,← mul_sub,norm_mul]

theorem outer_le (μ : Measure Z) [IsProbabilityMeasure μ] (b : ℝ) (p q : UnitTorus) :
    ‖edge μ V a x p q - ((b^2:ℝ):ℂ) * (joined a x p q + (multiplier a x 0:ℂ) * bare x p q)‖ ≤
      expense a x (outerError μ V x b p q) := by
  obtain ⟨_,hs⟩ := h.scalar μ
  obtain ⟨_,hq⟩ := h.point μ q
  rw [← edgeWick_eq]
  exact h.error_le μ _ (hs.product hq.conjugate) _ (edgeWick_int _ _ _ _ _)

theorem inner_le (μ : Measure Z) [IsProbabilityMeasure μ] (b : ℝ) (p q : UnitTorus) :
    ‖middle μ V a x p q - 2*((b^2:ℝ):ℂ)*joined a x p q‖ ≤
      expense a x (innerError μ V x b p q) := by
  obtain ⟨_,hp⟩ := h.point μ p
  obtain ⟨_,hq⟩ := h.point μ q
  rw [← midWick_eq]
  exact h.error_le μ _ (hp.product hq.conjugate) _ (midWick_int _ _ _ _ _)

variable (h₀ : ∀ p, (∫ z, evaluation μ D x z p ∂μ) = 0)
include h₀

theorem two_bound (p q : UnitTorus) :
    ‖twoForce μ V D x p q‖ ≤ expense a x (side μ V x p q) + expense a x (side μ V x q p) := by
  rw [h.two_split h₀]
  refine (norm_add_le _ _).trans (add_le_add (side_le _ _ _ _ _ _) ?_)
  rw [Complex.norm_conj]
  exact side_le _ _ _ _ _ _

theorem three_bound (b : ℝ) (p q : UnitTorus) :
    ‖threeForce μ V D x p q - ((b^2:ℝ):ℂ) *
      (4 * joined a x p q + 2 * (multiplier a x 0:ℂ) * bare x p q)‖ ≤
      expense a x (outerError μ V x b p q) + expense a x (outerError μ V x b q p) +
      expense a x (innerError μ V x b p q) := by
  let c := ((b^2:ℝ):ℂ)
  let d := (multiplier a x 0:ℂ)
  let e (r s : UnitTorus) := edge μ V a x r s - c*(joined a x r s+d*bare x r s)
  have he : threeForce μ V D x p q - c * (4 * joined a x p q + 2 * d * bare x p q) =
      e p q + conj (e q p) + (middle μ V a x p q - 2*c*joined a x p q) := by
    unfold e c d
    rw [h.three_split h₀,map_sub,map_mul,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
      joined_conj,bare_conj]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (h.outer_le μ _ _ _) ?_)) (h.inner_le μ _ _ _))
  rw [Complex.norm_conj]
  exact h.outer_le μ _ _ _

end Inputs
end Force
end Critical.Shield.Alarm.Mass
