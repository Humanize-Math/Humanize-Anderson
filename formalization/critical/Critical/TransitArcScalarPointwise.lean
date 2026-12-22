import Critical.TransitArcScalarSource
import Critical.TangentFlowWarmPay

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}
variable {ι : Type} {A : ι → Ω → ℝ} {U : ι → ℝ → Random Ω}
    {F : ι → I → Random Ω}


namespace Ordered
open Warm (Tap Represent KernelRow Line)
variable [IsFiniteMeasure μ]

theorem prod_top {X : ι → Random Ω} {S : Finset ι}
    (h : ∀ i ∈ S, MemLp (X i) ∞ μ) : MemLp (∏ i ∈ S, X i) ∞ μ := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact memLp_const _
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have ht := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ht.smul (h i (Finset.mem_insert_self _ _))

theorem prod_mark {X : ι → Random Ω} {S : Finset ι} {i : ι}
    (h : ∀ j ∈ S, MemLp (X j) 1 μ) (hy : ∀ j ∈ S, j ≠ i → MemLp (X j) ∞ μ) :
    MemLp (∏ j ∈ S, X j) 1 μ := by
  classical
  by_cases hi : i ∈ S
  · rw [← Finset.prod_erase_mul _ _ hi]
    exact (h i hi).smul (prod_top fun j hj =>
      hy j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  exact (prod_top (X:=X) (S:=S) fun j hj =>
    hy j hj (ne_of_mem_of_not_mem hj hi)).mono_exponent le_top

theorem prod_one {X : ι → Random Ω} {S : Finset ι} {α : Type} {v : ι → α} (hv : Injective v)
    (i : α) (h : ∀ j ∈ S, MemLp (X j) 1 μ)
    (hy : ∀ j ∈ S, v j ≠ i → MemLp (X j) ∞ μ) :
    MemLp (∏ j ∈ S, X j) 1 μ := by
  by_cases hi : ∃ j, v j = i
  · obtain ⟨j,rfl⟩ := hi
    exact prod_mark (i:=j) h fun k hk hkj => hy k hk (mt (@hv k j) hkj)
  exact (prod_top (X:=X) (S:=S) fun j hj =>
    hy j hj (fun he => hi ⟨j,he⟩)).mono_exponent le_top

theorem represented_add {α : Type} (S : Finset α) {f : α → Tap → ℂ}
    (h : ∀ j, Represent (E:=Warm.Fiber) (f j)) :
    Represent (E:=Warm.Fiber) (fun u : Tap => ∑ j ∈ S, f j u) := by
  choose x hx using h
  refine ⟨∑ j ∈ S, x j,fun L => ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => hx j L

end Ordered
end Critical.Tangent.Cubic
