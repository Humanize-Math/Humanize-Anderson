import FixedMass.ScreeningClockIndex
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! Measurability of a finite screened curve obtained from its
measurable frozen pieces on their closed intervals. -/

open Function MeasureTheory Set

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem measurable_screeningClockCurve {E : Type*} [MeasurableSpace E]
    (t : ℕ → ℝ) (n : ℕ) (T : ℝ) (f : ℕ → ℝ → E)
    (hF : ∀ j ≤ n, Measurable (fun s : Icc (t j) (if j=n then T else t (j+1)) ↦ f j s.1)) :
    Measurable (fun s : Icc (t 0) T ↦ f (screeningClockPrefixIndex t n s.1) s.1) := by
  let S := Icc (t 0) T
  let i (s : S) := screeningClockPrefixIndex t n s.1
  let g (s : S) := f (i s) s.1
  let V (j : Fin (n+1)) := Icc (t j.val) (if j.val=n then T else t (j.val+1))
  have hi : Measurable i := (measurable_screeningClockPrefixIndex t n).comp measurable_subtype_coe
  intro W hW
  let K (j : Fin (n+1)) : Set ℝ := Subtype.val ''
    ((fun s : V j ↦ f j.val s.1) ⁻¹' W)
  have hK (j : Fin (n+1)) : MeasurableSet (K j) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' (hF j.val (Nat.lt_succ_iff.mp j.isLt) hW)
  have hEq : g ⁻¹' W = ⋃ j : Fin (n+1), (i ⁻¹' {j.val}) ∩ (Subtype.val ⁻¹' K j) := by
    ext s
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · intro hs
      let j : Fin (n+1) := ⟨i s,Nat.lt_succ_iff.mpr (screeningClockPrefixIndex_le t n s.1)⟩
      have hV : s.1 ∈ V j := screeningClockPrefixIndex_mem_interval s.2
      exact ⟨j,rfl,⟨⟨s.1,hV⟩,hs,rfl⟩⟩
    · rintro ⟨j,hj,⟨u,hu,hu'⟩⟩
      change f (i s) s.1 ∈ W
      rw [hj,← hu']
      exact hu
  rw [hEq]
  exact MeasurableSet.iUnion fun j ↦
    (hi (MeasurableSet.singleton j.val)).inter (measurable_subtype_coe (hK j))

end FixedMass
