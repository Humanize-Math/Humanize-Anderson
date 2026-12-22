import Critical.TransitArcScalarPointwise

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

variable [Fintype ι] [DecidableEq ι]
local instance repParts : Fintype (Setoid ι) := diagramPartitionsFintype ι
local instance repBlocks (p : Setoid ι) : Fintype (Quotient p) := Fintype.ofFinite _

theorem updated_rep {X : ι → Random Ω} (i : ι)
    {p q : ℝ≥0∞} [ENNReal.HolderTriple q p 1] {U : Tap → Random Ω}
    (hu : KernelRow (E:=Warm.Fiber) μ p U)
    (hy : ∀ s : Setoid ι, ∀ b : Quotient s, ∀ j : Fiber s b, j.1 = i →
      MemLp (∏ k ∈ Finset.univ.erase j, X k.1) q μ) :
    Represent (E:=Warm.Fiber) (fun u : Tap => uvOrderedCumulant μ (update X i (U u))) := by
  refine represented_add (f:=fun s u =>
    (diagramPartitionWeight s : ℂ) * part μ s (update X i (U u))) Finset.univ ?_
  intro s
  apply Warm.Represent.left
  let b := Quotient.mk s i
  let j : Fiber s b := ⟨i,rfl⟩
  have he (u : Tap) : part μ s (update X i (U u)) =
      (∏ c ∈ Finset.univ.erase b, moment μ s c X) *
      avg μ (U u * ∏ k ∈ Finset.univ.erase j, X k.1) := by
    rw [part_fact s b j X (U u),mul_comm (U u),updated s b j]
    simp only [avg,moment,Finset.prod_apply]
  simp_rw [he]
  exact ((hu.combined (hy s b j rfl)).represent le_rfl).left _

theorem raw_rep {X : ι → Random Ω} (i : ι) {U : Tap → Random Ω}
    (hu : KernelRow (E:=Warm.Fiber) μ ∞ U)
    (hx : ∀ j, MemLp (X j) ∞ μ) :
    Represent (E:=Warm.Fiber) (fun u : Tap => uvOrderedCumulant μ (update X i (U u))) := by
  apply updated_rep (q:=1) i hu
  intro s b j _
  exact (prod_top (X:=fun k : Fiber s b => X k.1) (S:=Finset.univ.erase j)
    (fun k _ => hx k.1)).mono_exponent le_top

theorem slot_rep {X : ι → Random Ω} (i : ι) {U : Tap → Random Ω}
    (hu : KernelRow (E:=Warm.Fiber) μ 1 U)
    (hx : ∀ j, MemLp (X j) ∞ μ) :
    Represent (E:=Warm.Fiber) (fun u : Tap => uvOrderedCumulant μ (update X i (U u))) := by
  apply updated_rep (q:=∞) i hu
  intro s b j _
  exact prod_top fun k _ => hx k.1

theorem off_rep {X : ι → Random Ω} (i l : ι) {U : Tap → Random Ω}
    (hu : KernelRow (E:=Warm.Fiber) μ ∞ U)
    (hx : ∀ j, MemLp (X j) 1 μ) (hy : ∀ j, j ≠ l → MemLp (X j) ∞ μ) :
    Represent (E:=Warm.Fiber) (fun u : Tap => uvOrderedCumulant μ (update X i (U u))) := by
  apply updated_rep (q:=1) i hu
  intro s b j _
  exact prod_one (v:=Subtype.val) Subtype.val_injective l
    (fun k _ => hx k.1) (fun k _ => hy k.1)

end Ordered
end Critical.Tangent.Cubic
