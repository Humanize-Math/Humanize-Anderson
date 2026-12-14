import FixedMass.PhysicalMarkedMixedSplitGeometry
import FixedMass.PhysicalMarkedMixedChannelContinuity

/-! The nine actual terms in the mixed defect generator, indexed at
the current physical heat time. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedRemainderPartsFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

def physicalMarkedMixedRemainderParts {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m α τ : ℝ} (ht : 0 < α*τ) (V J : Ω → UnitTorusOperator) (b j : ℂ)
    (z : Fin 3 → UnitTorus) : Fin 9 → ℂ :=
  let K := physicalResidualConnector m α τ
  let A := physicalMarkedMixedUpwardAt P ht V J
  let D := physicalMarkedMixedBinaryAt P ht V J
  ![A J V K 0 z,A V J K 0 z,A V V K 1 z,
    D J V K 0 (markedMixedFullSplit 0) z,D V J K 0 (markedMixedEmptySplit 0) z,
    D V V K 1 (markedMixedEmptySplit 1) z,D V V K 1 (markedMixedFullSplit 1) z,
    D J V K 0 physicalMarkedMixedLeftSplit z-physicalMarkedDiagonalAttachment m α τ b j true false z,
    D V J K 0 physicalMarkedMixedRightSplit z-physicalMarkedDiagonalAttachment m α τ b j true true z]

set_option maxHeartbeats 1500000 in
theorem physicalMarkedMixedRemainder_sameHeat_eq_nine {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ α M : ℝ}
    (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2) (s : ℝ) (hM : 0 ≤ M)
    (V J : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M)
    (b j : ℂ) (z : Fin 3 → UnitTorus) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J (cutoffHeatLog m hr s) τ b j z =
      ∑ i : Fin 9,physicalMarkedMixedRemainderParts (m := m) P ht V J b j z i := by
  intro τ ht
  let K := physicalResidualConnector m α τ
  let A := physicalMarkedMixedUpwardAt P ht V J
  let D := physicalMarkedMixedBinaryAt P ht V J
  have h := physicalMarkedMixedGeneratorRemainder_sameHeat_eq_channels (m := m) P hr hα hα' s hM V J
    hV hJ hVb hJb b j z
  change _ = A J V K 0 z+A V J K 0 z+A V V K 1 z+
    (∑ q ∈ (hierarchyRemaining (0:Fin 2)).powerset.attach.erase (markedMixedEmptySplit 0),D J V K 0 q z)+
    (∑ q ∈ (hierarchyRemaining (0:Fin 2)).powerset.attach.erase (markedMixedFullSplit 0),D V J K 0 q z)+
    (∑ q ∈ (hierarchyRemaining (1:Fin 2)).powerset.attach,D V V K 1 q z)+
    (D J V K 0 physicalMarkedMixedLeftSplit z-physicalMarkedDiagonalAttachment m α τ b j true false z)+
    (D V J K 0 physicalMarkedMixedRightSplit z-physicalMarkedDiagonalAttachment m α τ b j true true z) at h
  rw [markedMixedSplit_attach_erase_empty,markedMixedSplit_attach_erase_full,markedMixedSplit_attach_eq_pair] at h
  rw [Finset.sum_singleton,Finset.sum_singleton,
    Finset.sum_insert (by simpa only [Finset.mem_singleton] using (markedMixedSplit_full_ne_empty (1:Fin 2)).symm),
    Finset.sum_singleton] at h
  rw [h]
  simp only [physicalMarkedMixedRemainderParts,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,add_zero]
  change A J V K 0 z+A V J K 0 z+A V V K 1 z+
    D J V K 0 (markedMixedFullSplit 0) z+D V J K 0 (markedMixedEmptySplit 0) z+
    (D V V K 1 (markedMixedEmptySplit 1) z+D V V K 1 (markedMixedFullSplit 1) z)+
    (D J V K 0 physicalMarkedMixedLeftSplit z-physicalMarkedDiagonalAttachment m α τ b j true false z)+
    (D V J K 0 physicalMarkedMixedRightSplit z-physicalMarkedDiagonalAttachment m α τ b j true true z) = _
  ring

end FixedMass
