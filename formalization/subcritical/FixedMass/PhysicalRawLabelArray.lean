import FixedMass.PhysicalCoupledRawPoissonMarks

/-! Conditional on the original and replacement counts, the original
double labels and replacement single labels fill one product array. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

def physicalRawLabelArray {n k : ℕ} (p : (Fin n → ℝ × ℝ) × (Fin k → ℝ)) :
    ((Fin n × Bool) ⊕ Fin k) → ℝ :=
  Sum.elim (fun ib ↦ if ib.2 then (p.1 ib.1).2 else (p.1 ib.1).1) p.2

theorem measurePreserving_physicalRawLabelArray (n k : ℕ) :
    let ν := ActivationDecisionTree.uniformMark
    MeasurePreserving (physicalRawLabelArray (n := n) (k := k))
      ((Measure.pi fun _ : Fin n ↦ ν.prod ν).prod (Measure.pi fun _ : Fin k ↦ ν))
      (Measure.pi fun _ : (Fin n × Bool) ⊕ Fin k ↦ ν) := by
  intro ν
  have hM : Measurable (physicalRawLabelArray (n := n) (k := k)) := by
    apply measurable_pi_lambda
    rintro (⟨i,b⟩ | j)
    · cases b
      · exact ((measurable_pi_apply i).comp measurable_fst).fst
      · exact ((measurable_pi_apply i).comp measurable_fst).snd
    · exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hM,(Measure.pi_eq (fun s hs ↦ ?_)).symm⟩
  let aSet (i : Fin n) := s (.inl (i,false)) ×ˢ s (.inl (i,true))
  let bSet (j : Fin k) := s (.inr j)
  let T := (univ.pi aSet) ×ˢ (univ.pi bSet)
  have hT : physicalRawLabelArray (n := n) (k := k) ⁻¹' (univ.pi s) = T := by
    ext p
    simp only [mem_preimage,mem_pi,mem_univ,true_implies,T,mem_prod,aSet,bSet]
    constructor
    · intro h
      exact ⟨fun i ↦ ⟨h (.inl (i,false)),h (.inl (i,true))⟩,fun j ↦ h (.inr j)⟩
    · intro h
      rintro (⟨i,b⟩ | j)
      · cases b
        · exact (h.1 i).1
        · exact (h.1 i).2
      · exact h.2 j
  rw [Measure.map_apply hM (MeasurableSet.pi countable_univ fun i _ ↦ hs i),hT]
  simp only [T,aSet,bSet,Measure.prod_prod,Measure.pi_pi,Fintype.prod_sum_type,Fintype.prod_prod_type,
    Fintype.prod_bool]
  apply congrArg₂ (· * ·) _ rfl
  exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _

end FixedMass
