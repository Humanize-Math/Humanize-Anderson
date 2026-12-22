import Critical.TangentFlowWarmTail


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmEnvelopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
variable {s : ℝ} {k : I} {V : Channels Ω}

def productRow (V : Channels Ω) (k l : I) (z : Ω) :=
  (V k l).tangent z*(V l k).value z + (V k l).value z*(V l k).tangent z

theorem product_mean (hb : Balanced μ V) (ha : ∀ i j, Admissible μ (V i j)) (k l : I) :
    Integrable (productRow V k l) μ ∧ meanSource μ V k l = avg μ (productRow V k l) := by
  have h₁ := (ha k l).finite.mul_of_top_left (ha l k).bounded
  have h₂ := (ha l k).finite.mul_of_top_right (ha k l).bounded
  refine ⟨h₁.add h₂,?_⟩
  change _ = avg μ ((V k l).tangent*(V l k).value+(V k l).value*(V l k).tangent)
  rw [avg_add h₁ h₂]
  by_cases hl : l = k
  · subst l
    simp only [meanSource,d2,pair,if_true]
    ring
  simp [meanSource,d2,pair,hl,hb.one k l (Ne.symm hl),hb.one l k hl]

def legCost (s : ℝ) (k l : I) (X : H) := 9 * spread s k l * ‖⟪e l,X⟫_ℂ‖

structure Columns (V : Channels Ω) (s : ℝ) (k : I) (z : Ω) (X Y : H) : Prop where
  left : ∀ l, ‖(V k l).value z‖ ≤ legCost s k l X
  right : ∀ l, ‖(V l k).value z‖ ≤ legCost s k l X
  push : ∀ l, ‖(V k l).tangent z‖ ≤ legCost s k l Y
  pull : ∀ l, ‖(V l k).tangent z‖ ≤ legCost s k l Y

omit [MeasurableSpace Ω] in
theorem Columns.product {z : Ω} {X Y : H} (h : Columns V (radiusTime t) k z X Y)
    (u : Finset I) :
    ‖∑ l ∈ u, coeff a t l * productRow V k l z‖ ≤
      5184*radiusTime t*spread (radiusTime t) k k * (‖X‖*‖Y‖) := by
  have h₀ := channel_pair (a:=a) (t:=t) k X Y
    (fun l => (V k l).value z) (fun l => (V l k).tangent z) h.left h.pull u
  have h₁ := channel_pair (a:=a) (t:=t) k Y X
    (fun l => (V k l).tangent z) (fun l => (V l k).value z) h.push h.right u
  simp only [productRow,mul_add,Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₀).trans_eq (by ring))

theorem column_mean {X Y : Ω → H}
    (hb : Balanced μ V) (ha : ∀ i j, Admissible μ (V i j))
    (hs : Summable (fun l => coeff a t l * meanSource μ V k l))
    (hv : ∀ᵐ z ∂μ, Columns V (radiusTime t) k z (X z) (Y z))
    (hi : Integrable (fun z => ‖X z‖*‖Y z‖) μ) :
    ‖∑' l, coeff a t l * meanSource μ V k l‖ ≤
      5184*radiusTime t*spread (radiusTime t) k k * ∫ z, ‖X z‖*‖Y z‖ ∂μ := by
  refine le_of_tendsto' hs.hasSum.norm fun u => ?_
  have h₀ := product_mean hb ha k
  have he (l) : coeff a t l * meanSource μ V k l =
      ∫ z, coeff a t l * productRow V k l z ∂μ := by
    rw [(h₀ l).2,avg,integral_const_mul]
  simp_rw [he]
  rw [← integral_finset_sum u (f:=fun l z => coeff a t l * productRow V k l z)
    (fun l _ => (h₀ l).1.const_mul _),← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul _) (hv.mono fun _ hz => hz.product u)

end Warm

end Critical.Tangent.Cubic
