import Critical.TransitArcWeightedCost
import Critical.SpatialSplit

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcWeightedFilterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcWeightedFilterTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 35000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}


variable {W : Fin b.n → ℝ}

open LinearFlow.Meter RealAxis
variable {α β γ : ℝ} {S T : Op}


def SmallHeat (r τ : ℝ) : Prop := τ = r ∨ τ = r+r ∨ τ = r+r+r

theorem op_eq_of_action (h : ∀ f : H, S f = T (M f)) : T*M = S := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.mul_apply,h]

theorem heat_product (d : HeatSymbol) {s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    heat d r*heat d s = heat d (r+s) := by
  exact op_eq_of_action (S:=heat d (r+s)) (T:=heat d r) (M:=heat d s)
    (Shield.Spatial.heat_add d hr hs)

theorem CellDecay.increase (h : CellDecay b M κ A W) (hw : ∀ i, 0 ≤ W i) (ha : A ≤ B) :
    CellDecay b M κ B W := by
  intro i j u v hu hv
  refine (h i j hu hv).trans ?_
  have hi := hw i
  gcongr

theorem right_filter (d : HeatSymbol) (hr : 0 < r)
    (h : ∀ τ, SmallHeat r τ → CellDecay b (M*heat d τ) κ A W) :
    CellDecay b (M*threeFilter d r k) κ (filterCost d r k*A) W := by
  unfold threeFilter filterCost
  refine (h r (Or.inl rfl)).right_three ?_ ?_ (heatRefund d r 0) (heatRefund d r k) (heatRefund d r (-k))
  · rw [heat_product d hr hr]
    exact h _ (Or.inr (Or.inl rfl))
  · rw [heat_product d hr hr,heat_product d (add_pos hr hr) hr]
    exact h _ (Or.inr (Or.inr rfl))

theorem left_filter (d : HeatSymbol) (hr : 0 < r)
    (h : ∀ τ, SmallHeat r τ → CellDecay b (heat d τ*M) κ A W) :
    CellDecay b (threeFilter d r k*M) κ (filterCost d r k*A) W := by
  unfold threeFilter filterCost
  refine (h r (Or.inl rfl)).left_three ?_ ?_ (heatRefund d r 0) (heatRefund d r k) (heatRefund d r (-k))
  · rw [heat_product d hr hr]
    exact h _ (Or.inr (Or.inl rfl))
  · rw [heat_product d hr hr,heat_product d (add_pos hr hr) hr]
    exact h _ (Or.inr (Or.inr rfl))

theorem both_filters (d : HeatSymbol) (hr : 0 < r)
    (h : ∀ τ, SmallHeat r τ → ∀ u, SmallHeat r u →
      CellDecay b (heat d τ*M*heat d u) κ A W) :
    CellDecay b (threeFilter d r k*M*threeFilter d r k) κ
      (filterCost d r k*(filterCost d r k*A)) W := by
  rw [mul_assoc]
  apply left_filter (M:=M*threeFilter d r k) k d hr
  intro τ hτ
  rw [← mul_assoc]
  exact right_filter k d hr (h τ hτ)

end Critical.Trajectory.FirstContact.Outer.Modulation
