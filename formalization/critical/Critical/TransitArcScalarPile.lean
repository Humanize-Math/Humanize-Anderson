import Critical.TransitArcScalarPointwise
import Critical.TangentFlowSpaceCompensated

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type}

namespace Ordered
open Warm (Tap Represent KernelRow Line)

variable [DecidableEq ι]

def pile (X : ι → Slot Ω) (S : Finset ι) : Slot Ω :=
  ⟨∏ j ∈ S, (X j).value, ∑ i ∈ S, (∏ j ∈ S.erase i, (X j).value)*(X i).tangent⟩

omit [MeasurableSpace Ω] in
theorem pile_single (X : ι → Slot Ω) (i : ι) : pile X {i} = X i := by
  simp [pile]

omit [MeasurableSpace Ω] in
theorem pile_insert (X : ι → Slot Ω) (S : Finset ι) {i : ι} (hi : i ∉ S) :
    pile X (insert i S) = twin (X i) (pile X S) := by
  unfold pile twin
  simp only [Finset.prod_insert hi,Finset.sum_insert hi,Finset.erase_insert hi]
  rw [mul_comm _ (X i).tangent,Finset.mul_sum]
  refine congrArg (Slot.mk _) (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_))
  have hj' : j ≠ i := ne_of_mem_of_not_mem hj hi
  have he : (insert i S).erase j = insert i (S.erase j) := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_erase]
    by_cases h : k = i
    · subst k; simp [hj'.symm]
    simp [h]
  have hf : i ∉ S.erase j := fun hh => hi (Finset.mem_of_mem_erase hh)
  rw [he,Finset.prod_insert hf,mul_assoc]

variable [Fintype ι] [IsFiniteMeasure μ]

omit [MeasurableSpace Ω] [Fintype ι] in
theorem single_update (X : ι → Slot Ω) (i : ι) :
    select X i = update (values X) i (X i).tangent := by
  funext j
  by_cases hj : j = i
  · subst j; rw [select,if_pos rfl,update_self]
  rw [select,if_neg hj,update_of_ne hj]
  rfl

theorem moments (p : Setoid ι) (b : Quotient p) {X : ι → Slot Ω}
    (h : ∀ i, Cubic.Admissible μ (X i)) :
    avg μ (pile (fun i : Fiber p b => X i.1) Finset.univ).tangent =
      ∑ i : Fiber p b, moment μ p b (select X i.1) := by
  have hi (i : Fiber p b) : Integrable
      ((∏ j ∈ Finset.univ.erase i, (X j.1).value)*(X i.1).tangent) μ :=
    (h i.1).finite.mul_of_top_right (prod_top fun j _ => (h j.1).bounded)
  simp only [avg,pile,Finset.sum_apply]
  rw [integral_finset_sum _ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [single_update]
  have he := updated p b i (values X) (X i.1).tangent
  simp only [values] at he
  rw [he]
  simp only [moment,values,Finset.prod_apply]

end Ordered
end Critical.Tangent.Cubic
