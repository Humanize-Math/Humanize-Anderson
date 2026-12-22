import Critical.HeatProduct
import Critical.ShortSlots

/-! The six central assignments in the leading third cumulant.
Each external slot has two ends. All contractions are evaluated before
taking the short-scale limit. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 110000

abbrev Ends := UnitTorus × UnitTorus
abbrev Triple (E : Type*) := (E × E) × E

structure Legs (E : Type*) [MeasurableSpace E] where
  atPair : Ends → Measure E
  finite : ∀ t, IsFiniteMeasure (atPair t)

namespace Legs
variable {E : Type*} [MeasurableSpace E] (l : Legs E)

def join (F : Triple E → ℝ) (s t u : Ends) :=
  ∫ p, F p ∂((l.atPair s).prod (l.atPair t)).prod (l.atPair u)

def six (F : Triple E → ℝ) (p : Ends) :=
  let t := (p.1,p.1)
  let u := (p.2,p.2)
  l.join F p t u + l.join F p u t + l.join F t p u +
    l.join F u p t + l.join F t u p + l.join F u t p

theorem join_product (A : E → ℝ) (s t u : Ends) :
    l.join (slotProd (slotProd A A) A) s t u =
      ((∫ y, A y ∂l.atPair s)*(∫ y, A y ∂l.atPair t))*(∫ y, A y ∂l.atPair u) := by
  letI := l.finite s
  letI := l.finite t
  letI := l.finite u
  unfold join slotProd
  rw [integral_prod_mul (fun p : E × E => A p.1 * A p.2) A,integral_prod_mul A A]

theorem contraction (A : E → ℝ) (v : UnitTorus → ℝ)
    (hl : ∀ t : Ends, (∫ y, A y ∂l.atPair t) = v t.1 * v t.2) (p : Ends) :
    l.six (slotProd (slotProd A A) A) p = 6 * (v p.1)^3 * (v p.2)^3 := by
  simp only [six,l.join_product,hl]
  ring

end Legs

/-- Every residual test has at least one endpoint which is integrated
against the spatial profile. The other test factors only cost suprema. -/
structure Anchor {X Y : Type*} [MeasurableSpace X] (m : Measure X)
    (F U : X → ℝ) (cost : ℝ) (proj : X → Y) where
  weight : Y → ℝ
  nonneg : ∀ y, 0 ≤ weight y
  multiplier : ℝ
  positive : 0 ≤ multiplier
  localized : ∀ p, |F p| ≤ multiplier * weight (proj p)
  integrable : Integrable (fun p => weight (proj p)*|U p|) m
  mass : multiplier * (∫ p, weight (proj p)*|U p| ∂m) ≤ cost

namespace Anchor
variable {X Y : Type*} [MeasurableSpace X] {m : Measure X} {F : X → ℝ}
  {proj : X → Y} {cost : ℝ}

theorem bound {U : X → ℝ} (h : Anchor m F U cost proj) :
    |∫ p, F p * U p ∂m| ≤ cost := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.integrable.const_mul h.multiplier) ?_).trans ?_
  · filter_upwards with p
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.localized p) (abs_nonneg _)
  · rw [integral_const_mul]
    exact h.mass

end Anchor
end Critical.ShortTest
