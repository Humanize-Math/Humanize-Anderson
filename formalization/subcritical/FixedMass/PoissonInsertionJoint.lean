import FixedMass.PoissonInsertionMonotone
import FixedMass.ScreeningRareSupport

/-! Joint measurability of a marked Poisson insertion. -/

open Function MeasureTheory Set

namespace FixedMass

theorem measurable_insertCandidate_joint {X : Type*} [MeasurableSpace X] (x₀ : X) :
    Measurable (fun z : X × CandidateConfiguration X ↦ insertCandidate z.1 z.2) := by
  let Z := X × CandidateConfiguration X
  let F (n : ℕ) (z : Z) := candidateMk (n+1)
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) (0 : Fin (n+1))).symm
      (z.1,fun j : Fin n ↦ candidateAt x₀ j z.2))
  have hF (n : ℕ) : Measurable (F n) := by
    apply (measurable_candidate_mk _).comp
    apply (MeasurableEquiv.measurable _).comp
    exact measurable_fst.prodMk (measurable_pi_lambda _ fun j ↦
      (measurable_candidateAt x₀ j).comp measurable_snd)
  have hEq (z : Z) : insertCandidate z.1 z.2 = F z.2.1 z := by
    have h (j : Fin z.2.1) : candidateAt x₀ j z.2 = z.2.2 j := by simp [candidateAt,j.isLt]
    simp only [F,h]
    rfl
  intro S hS
  have hPre : {z : Z | insertCandidate z.1 z.2 ∈ S} = ⋃ n : ℕ, {z : Z | z.2.1 = n} ∩ (F n ⁻¹' S) := by
    ext z
    simp only [hEq,mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
    exact ⟨fun h ↦ ⟨z.2.1,rfl,h⟩,by rintro ⟨n,hn,h⟩; rwa [hn]⟩
  change MeasurableSet {z : Z | insertCandidate z.1 z.2 ∈ S}
  rw [hPre]
  exact MeasurableSet.iUnion fun n ↦
    (((measurable_candidate_length (X := X)).comp measurable_snd) (measurableSet_singleton n)).inter (hF n hS)

end FixedMass
