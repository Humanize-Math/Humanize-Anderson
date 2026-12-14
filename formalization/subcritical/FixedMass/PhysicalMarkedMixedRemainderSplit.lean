import FixedMass.PhysicalMarkedMixedDefect
import FixedMass.PhysicalMarkedMixedLeadingChannels
import FixedMass.PhysicalMixedGeneratorSplit

/-! At the current heat radius the mixed remainder consists of the
three joint cumulant channels, the nonleading binary channels, and
the two leading binary diagonal replacement errors. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedRemainderFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

def physicalMarkedMixedUpwardAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V J A B : Ω → UnitTorusOperator) (K : UnitTorus → ℂ)
    (i : Fin 2) (z : Fin 3 → UnitTorus) : ℂ :=
  endpointUpwardSource (physicalMixedUpwardDaughter P ht (![J,V] : Fin 2 → _) A B i)
    K (Fin.cons (α := fun _ => UnitTorus) 0 z ∘ coarseCovarianceOrder)

def physicalMarkedMixedBinaryAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V J A B : Ω → UnitTorusOperator) (K : UnitTorus → ℂ)
    (i : Fin 2) (S : (hierarchyRemaining i).powerset) (z : Fin 3 → UnitTorus) : ℂ :=
  let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
  endpointBinarySource
    (physicalMixedBinaryDaughter P ht (fun j : {k : Fin 2 // k ∈ S.1} => U j.1) A false)
    (physicalMixedBinaryDaughter P ht (fun j : {k : Fin 2 // k ∈ hierarchyRemaining i \ S.1} => U j.1) B true)
    K ((Fin.cons (α := fun _ => UnitTorus) 0 z ∘ coarseCovarianceOrder) ∘
      binaryExteriorEquiv i (Finset.mem_powerset.mp S.2))

def physicalMarkedMixedLeftSplit : (hierarchyRemaining (0:Fin 2)).powerset :=
  ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩

def physicalMarkedMixedRightSplit : (hierarchyRemaining (0:Fin 2)).powerset :=
  ⟨hierarchyRemaining (0:Fin 2),Finset.mem_powerset.mpr (Finset.Subset.rfl)⟩

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedInsertion_sameHeat_eq_sources {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ α M : ℝ}
    (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2) (s : ℝ) (hM : 0 ≤ M)
    (V J A B : Ω → UnitTorusOperator) (i : Fin 2)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hA : ∀ f, Measurable (fun ω => A ω f)) (hB : ∀ f, Measurable (fun ω => B ω f))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M)
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M)
    (z : Fin 3 → UnitTorus) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let H := cutoffHeatLog m hr s
    let K := physicalResidualConnector m α τ
    physicalMarkedMixedInsertion P ht V J A B H i z =
      physicalMarkedMixedUpwardAt P ht V J A B K i z+
        ∑ S ∈ (hierarchyRemaining i).powerset.attach,physicalMarkedMixedBinaryAt P ht V J A B K i S z := by
  intro τ ht H K
  let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
  have hU (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => U i ω f) := by
    fin_cases i
    · exact hJ f
    · exact hV f
  have hUb (i : Fin 2) (ω : Ω) : ‖U i ω‖ ≤ M := by
    fin_cases i
    · exact hJb ω
    · exact hVb ω
  exact physicalMixedGeneratorSlot_eq_upward_add_binary P hr hα hα' s hM U A B hU hA hB hUb hAb hBb i
    (Fin.cons 0 z ∘ coarseCovarianceOrder)

set_option maxHeartbeats 1700000 in
theorem physicalMarkedMixedGeneratorRemainder_sameHeat_eq_channels {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ α M : ℝ}
    (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2) (s : ℝ) (hM : 0 ≤ M)
    (V J : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M)
    (b j : ℂ) (z : Fin 3 → UnitTorus) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let H := cutoffHeatLog m hr s
    let K := physicalResidualConnector m α τ
    let A := physicalMarkedMixedUpwardAt P ht V J
    let D := physicalMarkedMixedBinaryAt P ht V J
    let S₀ := physicalMarkedMixedLeftSplit
    let S₁ := physicalMarkedMixedRightSplit
    let S (i : Fin 2) := (hierarchyRemaining i).powerset.attach
    physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J H τ b j z =
      A J V K 0 z+A V J K 0 z+A V V K 1 z+
      (∑ q ∈ (S 0).erase S₀,D J V K 0 q z)+(∑ q ∈ (S 0).erase S₁,D V J K 0 q z)+
      (∑ q ∈ S 1,D V V K 1 q z)+
      (D J V K 0 S₀ z-physicalMarkedDiagonalAttachment m α τ b j true false z)+
      (D V J K 0 S₁ z-physicalMarkedDiagonalAttachment m α τ b j true true z) := by
  intro τ ht H K A D S₀ S₁ S
  have hJV := physicalMarkedMixedInsertion_sameHeat_eq_sources (m := m) P hr hα hα' s hM V J J V 0 hV hJ hJ hV
    hVb hJb hJb hVb z
  have hVJ := physicalMarkedMixedInsertion_sameHeat_eq_sources (m := m) P hr hα hα' s hM V J V J 0 hV hJ hV hJ
    hVb hJb hVb hJb z
  have hVV := physicalMarkedMixedInsertion_sameHeat_eq_sources (m := m) P hr hα hα' s hM V J V V 1 hV hJ hV hV
    hVb hJb hVb hVb z
  have hDiag := physicalMarkedDiagonalAttachments_eq_treeDerivative (m := m) hα hα' (cutoffTime_pos hr s) b j true z
  change physicalMarkedMixedInsertion P ht V J J V H 0 z +
    physicalMarkedMixedInsertion P ht V J V J H 0 z+
    physicalMarkedMixedInsertion P ht V J V V H 1 z-
    (Real.exp (-(m*τ)) : ℂ)*(b*j)*physicalMarkedMixedTreeFixedHeatDerivative true (α*τ) τ z = _
  change _ = A J V K 0 z+∑ q ∈ S 0,D J V K 0 q z at hJV
  change _ = A V J K 0 z+∑ q ∈ S 0,D V J K 0 q z at hVJ
  change _ = A V V K 1 z+∑ q ∈ S 1,D V V K 1 q z at hVV
  rw [hJV,hVJ,hVV,← hDiag]
  have h₀ : S₀ ∈ S 0 := Finset.mem_attach _ _
  have h₁ : S₁ ∈ S 0 := Finset.mem_attach _ _
  rw [← Finset.sum_erase_add (S 0) (fun q => D J V K 0 q z) h₀,
    ← Finset.sum_erase_add (S 0) (fun q => D V J K 0 q z) h₁]
  ring

end FixedMass
