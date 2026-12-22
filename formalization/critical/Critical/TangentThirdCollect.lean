import Critical.TangentThirdExpand

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3CollectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3CollectTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Tangent.Cubic (triple_swap triple_tail)
variable {ι : Type} [Fintype ι] {V U Q : ι → ι → Ω → ℂ}

def tiles (V : ι → ι → Ω → ℂ) := ∑ i, ∑ j, V i j

theorem tiles_finite (hv : ∀ i j, InFourth P (V i j)) : InFourth P (tiles V) :=
  InFourth.finite_sum _ fun i => InFourth.finite_sum _ (hv i)

theorem triple_tiles (hv : ∀ i j, InFourth P (V i j)) (hy : InFourth P Y) (hz : InFourth P Z) :
    τ₃ μ (tiles V) Y Z = ∑ i, ∑ j, τ₃ μ (V i j) Y Z := by
  rw [tiles,InFourth.triple_sum _ (fun i => InFourth.finite_sum _ (hv i)) hy hz]
  exact Finset.sum_congr rfl fun i _ => InFourth.triple_sum _ (hv i) hy hz

theorem triple_grid (hv : ∀ i j, InFourth P (V i j)) (hu : ∀ i j, InFourth P (U i j))
    (hq : ∀ i j, InFourth P (Q i j)) :
    τ₃ μ (tiles V) (tiles U) (tiles Q) =
       ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, τ₃ μ (V i j) (U k l) (Q a b) := by
  rw [triple_tiles hv (tiles_finite hu) (tiles_finite hq)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [triple_swap,triple_tiles hu (hv i j) (tiles_finite hq)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [triple_tail,triple_swap,triple_tiles hq (hu k l) (hv i j)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [triple_tail,triple_swap,triple_tail]

theorem norm_grid {d : ι → ι → ι → ι → ι → ι → ℂ}
    {f : ι → ι → ι → ι → ι → ι → ℝ}
    (h : ∀ i j k l a b, ‖d i j k l a b‖ ≤ f i j k l a b) :
    ‖∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, d i j k l a b‖ ≤
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, f i j k l a b := by
  repeat' refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  exact h _ _ _ _ _ _

end Residual
end Critical.Trajectory.FirstContact.Outer
