import FixedMass.PhysicalCandidateScheduleBound
import FixedMass.PhysicalJumpCellDecomposition
import FixedMass.CoreStripCellAssembly

/-! Every pre-jump and post-jump state is read from the same physical
noise and marked configuration. Prefix restriction also preserves
the centering and the real probability of deviation events. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalScreeningPrefixOperator {Ω : Type*} [MeasurableSpace Ω] {n ℓ : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (h : ℓ ≤ n) (p : Ω × (Fin n → UnitTorusCandidate)) : UnitTorusOperator :=
  (physicalScreeningOnProduct m hm U (q ∘ Fin.castLE h)).operator (screeningPrefixView h p)

theorem measurable_screeningPrefixView {Ω : Type*} [MeasurableSpace Ω] {n ℓ : ℕ}
    (h : ℓ ≤ n) : Measurable (screeningPrefixView (Ω := Ω) h) := by
  apply measurable_fst.prodMk
  exact measurable_pi_lambda _ fun i ↦ (measurable_pi_apply (Fin.castLE h i)).comp measurable_snd

def physicalScreeningOnSchedulePrefix {Ω : Type*} [MeasurableSpace Ω] {n ℓ : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (h : ℓ ≤ n) : ScreeningPotentialSection (Ω × (Fin n → UnitTorusCandidate)) :=
  (physicalScreeningOnProduct m hm U (q ∘ Fin.castLE h)).reindex
    (screeningPrefixView h) (measurable_screeningPrefixView h)

theorem physicalScreeningOnSchedulePrefix_operator {Ω : Type*} [MeasurableSpace Ω] {n ℓ : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (h : ℓ ≤ n) (p : Ω × (Fin n → UnitTorusCandidate)) :
    (physicalScreeningOnSchedulePrefix m hm U q h).operator p = physicalScreeningPrefixOperator m hm U q h p :=
  ScreeningPotentialSection.operator_reindex ..

theorem physicalScreeningPrefixOperator_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (p : Ω × (Fin n → UnitTorusCandidate)) :
    physicalScreeningPrefixOperator m hm U q (Nat.zero_le n) p = U.operator p.1 := by
  unfold physicalScreeningPrefixOperator physicalScreeningOnProduct
  rw [List.ofFn_zero,physicalScreeningPath]
  exact U.operator_reindex Prod.fst measurable_fst _

theorem physicalScreeningPrefixOperator_all {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (p : Ω × (Fin n → UnitTorusCandidate)) :
    physicalScreeningPrefixOperator m hm U q (le_refl n) p = (physicalScreeningOnProduct m hm U q).operator p := by
  have hCast : (Fin.castLE (le_refl n) : Fin n → Fin n) = id := funext (fun _ ↦ Fin.ext rfl)
  simp only [physicalScreeningPrefixOperator,screeningPrefixView,hCast,comp_id,Prod.mk.eta]

theorem physicalScreeningPrefixOperator_post {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (i : Fin n) (p : Ω × (Fin n → UnitTorusCandidate)) :
    physicalScreeningPrefixOperator m hm U q i.isLt p =
      (physicalScreeningOnProduct m hm U (physicalStagePrefix q i)).operator (screeningPrefixView i.isLt p) :=
  rfl

theorem physicalScreeningPrefixOperator_pre {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (i : Fin n) (p : Ω × (Fin n → UnitTorusCandidate)) :
    physicalScreeningPrefixOperator m hm U q (Nat.le_of_lt i.isLt) p =
      (physicalScreeningPrefixSection m hm U (physicalStagePrefix q i)).operator (screeningPrefixView i.isLt p) := by
  let h := Nat.le_of_lt i.isLt
  have hCast : Fin.castLE i.isLt ∘ (Fin.castSucc : Fin i.val → Fin (i.val+1)) = Fin.castLE h :=
    funext (fun _ ↦ Fin.ext rfl)
  have hQ : physicalStagePrefix q i ∘ Fin.castSucc = q ∘ Fin.castLE h := by
    simp only [physicalStagePrefix,comp_assoc,hCast]
  rw [physicalScreeningPrefixSection,ScreeningPotentialSection.operator_reindex,hQ]
  have hV : (Prod.fst ∘ screeningLastView) (screeningPrefixView i.isLt p) = screeningPrefixView h p := by
    apply Prod.ext rfl
    change (p.2 ∘ Fin.castLE i.isLt) ∘ Fin.castSucc = p.2 ∘ Fin.castLE h
    rw [comp_assoc,hCast]
  rw [hV]
  rfl

theorem centeredKernelStatistic_comp_measurePreserving
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) (F : Ξ → ℝ) (hF : Measurable F) (p : Ω) :
    centeredKernelStatistic μ (F ∘ f) p = centeredKernelStatistic ν F (f p) := by
  have h : (∫ x, F (f x) ∂μ) = ∫ y, F y ∂ν := by
    calc
      _ = ∫ y, F y ∂Measure.map f μ := (integral_map hf.measurable.aemeasurable hF.aestronglyMeasurable).symm
      _ = _ := by rw [hf.map_eq]
  simp only [centeredKernelStatistic,Function.comp_apply,h]

theorem measureReal_centeredKernelStatistic_abs_gt_comp_measurePreserving
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) (F : Ξ → ℝ) (hF : Measurable F) (t : ℝ) :
    μ.real {p | t < |centeredKernelStatistic μ (F ∘ f) p|} =
      ν.real {p | t < |centeredKernelStatistic ν F p|} := by
  let A : Set Ξ := {p | t < |centeredKernelStatistic ν F p|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const ((hF.sub_const _).abs)
  have hEq : {p | t < |centeredKernelStatistic μ (F ∘ f) p|} = f ⁻¹' A := by
    ext p
    simp only [A,mem_setOf_eq,mem_preimage,centeredKernelStatistic_comp_measurePreserving hf F hF]
  rw [hEq,Measure.real,Measure.real,hf.measure_preimage hA.nullMeasurableSet]

end FixedMass
