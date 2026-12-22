import Mathlib.Probability.Kernel.Condexp
import Critical.AnnulusFrozenObserve
import Critical.AnnulusFrozenBudget

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
     (μ : Measure α) [IsProbabilityMeasure μ] (hm : m ≤ m₀)

/-- Conditional refresh of all coordinates outside the selected information. -/
def kernel : Kernel α α := (condExpKernel μ m).comap id (measurable_id'' hm)

instance kernelMarkov : IsMarkovKernel (kernel μ hm) := by
  unfold kernel
  infer_instance

def law : Measure (α × α) := μ ⊗ₘ kernel μ hm

instance lawProbability : IsProbabilityMeasure (law μ hm) := by
  unfold law
  infer_instance

theorem first : MeasurePreserving Prod.fst (law μ hm) μ :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

/-- On the part of the product σ-algebra with first coordinate restricted to
the saved information, the coupled measure is exactly the diagonal law. -/
theorem diagonal {s : Set (α × α)} (hs : MeasurableSet[m.prod m₀] s) :
    law μ hm s = μ {x | (x,x) ∈ s} := by
  have ht : MeasurableSet s :=
    (((measurable_id'' hm).comp measurable_fst).prodMk measurable_snd) hs
  rw [law, Measure.compProd_apply ht]
  change (∫⁻ x, (condExpKernel μ m x) (Prod.mk x ⁻¹' s) ∂μ) = _
  rw [← lintegral_trim hm (Kernel.measurable_kernel_prodMk_left
    (κ := condExpKernel μ m) hs), ← Measure.compProd_apply hs, compProd_trim_condExpKernel hm,
    Measure.map_apply ((measurable_id'' hm).prodMk measurable_id) hs]
  rfl

theorem second : MeasurePreserving Prod.snd (law μ hm) μ := by
  refine ⟨measurable_snd,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_snd hs]
  exact diagonal μ hm (measurable_snd hs)

theorem same {X : Type*} [MeasurableSpace X] [AddGroup X] [MeasurableSingletonClass X]
    [MeasurableSub₂ X] {F : α → X} (hf : Measurable[m] F) :
    ∀ᵐ z ∂law μ hm, F z.1 = F z.2 := by
  have hs : MeasurableSet[m.prod m₀] {z : α × α | F z.1 = F z.2} :=
    measurableSet_eq_fun (hf.comp measurable_fst) ((hf.mono hm le_rfl).comp measurable_snd)
  apply ae_iff.mpr
  change law μ hm {z : α × α | F z.1 = F z.2}ᶜ = 0
  rw [diagonal μ hm hs.compl]
  simp

end Critical.Tangent.Even.Pieces.Twin
