import Critical.TransitArcScalarPile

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

variable [Fintype ι]
local instance changeParts : Fintype (Setoid ι) := diagramPartitionsFintype ι
local instance changeBlocks (p : Setoid ι) : Fintype (Quotient p) := Fintype.ofFinite _

theorem block_marks (μ : Measure Ω) (X : ι → Slot Ω) (p : Setoid ι) :
    (∑ i, part μ p (select X i)) =
    ∑ b : Quotient p, (∏ c ∈ Finset.univ.erase b, moment μ p c (values X)) *
      ∑ i : Fiber p b, moment μ p b (select X i.1) := by
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_sigma']
  symm
  refine Eq.trans ?_ ((Equiv.sigmaFiberEquiv (Quotient.mk p)).sum_comp
    (fun i => part μ p (select X i)))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_update,single_update]
  exact (part_fact p i.1 i.2 _ _).symm

theorem linear_formula (μ : Measure Ω) (X : ι → Slot Ω) :
    linear μ X = ∑ p : Setoid ι, (diagramPartitionWeight p : ℂ) * ∑ i, part μ p (select X i) := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem invariant [IsFiniteMeasure μ] {X Y : ι → Slot Ω}
    (hx : ∀ i, Cubic.Admissible μ (X i)) (hy : ∀ i, Cubic.Admissible μ (Y i))
    (he : ∀ i, (X i).value = (Y i).value)
    (ht : ∀ (p : Setoid ι) (b : Quotient p),
      avg μ (pile (fun i : Fiber p b => X i.1) Finset.univ).tangent =
      avg μ (pile (fun i : Fiber p b => Y i.1) Finset.univ).tangent) :
    linear μ X = linear μ Y := by
  have hh : values X = values Y := funext he
  rw [linear_formula,linear_formula]
  apply Finset.sum_congr rfl
  intro p _
  rw [block_marks,block_marks,hh]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun b _ => ?_)
  rw [← moments p b hx,← moments p b hy,ht]

end Ordered
end Critical.Tangent.Cubic
