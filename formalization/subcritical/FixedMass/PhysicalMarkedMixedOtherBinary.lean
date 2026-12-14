import FixedMass.PhysicalMarkedMixedBinaryBound
import FixedMass.PhysicalMarkedMixedSplitGeometry

/-! Each nonleading split contains one ordinary mean and one two-slot
marked cumulant, with the physical scales of those two factors. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedOtherBinaryFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

set_option maxHeartbeats 2600000 in
theorem exists_physicalMarkedMixedOtherBinary_empty_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {m r M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 → 0 ≤ M →
      ∀ (V J B : Ω → UnitTorusOperator) (i : Fin 2)
        (j : Option {k : Fin 2 // k ∈ hierarchyRemaining i \ (markedMixedEmptySplit i).1}),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
      let S := markedMixedEmptySplit i
      let K := physicalResidualConnector m α (r^2)
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ f, Measurable (fun ω => B ω f)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) → (∀ ω, ‖B ω‖ ≤ M) →
      physicalMixedBinarySlots (fun q : {k : Fin 2 // k ∈ hierarchyRemaining i \ S.1} => U q.1) B =
        physicalOneMarkedSlots V J j →
      (∀ {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (fun _ : I => V) ((a+·) ∘ x) = physicalHeatCumulant P ht (fun _ : I => V) x) →
      (∀ {I : Type} [Fintype I] (j : I) (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) ((a+·) ∘ x) =
          physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) x) →
      ENNReal.ofReal (scaledCumulantNorm (-2) r (physicalMarkedMixedBinaryAt P ht V J V B K i S)) ≤
        ENNReal.ofReal C*(physicalArityProfile P ht V r 8 1*physicalMarkedArityProfile P ht V J r 8 2) := by
  obtain ⟨C,hC,h⟩ := exists_physicalMarkedMixedBinary_norm_le hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r M hm hr hr₁ hM V J B i j ht U S K hV hJ hB hVb hJb hBb hSlots hSta hStaJ
  let I₁ := {k : Fin 2 // k ∈ S.1}
  let I₂ := {k : Fin 2 // k ∈ hierarchyRemaining i \ S.1}
  let U₁ (q : I₁) := U q.1
  let U₂ (q : I₂) := U q.1
  let F := physicalMixedBinaryDaughter P ht U₁ V false
  let G := physicalMixedBinaryDaughter P ht U₂ B true
  have hEmpty : S.1 = ∅ := rfl
  have hFull : (hierarchyRemaining i \ S.1).card = 1 := by
    rw [hEmpty,Finset.sdiff_empty,hierarchyRemaining_finTwo_eq_singleton,Finset.card_singleton]
  have hF : F = physicalBinaryDaughter (J := I₁) P ht V false :=
    physicalOrdinaryMixedBinaryDaughter_eq P ht U₁ V false (fun q => (Finset.not_mem_empty _ q.2).elim)
  have hFS (a : UnitTorus) (x : Option (Option (I₁ × Bool)) → UnitTorus) :
      F (fun q => a+x q) = F x := by
    rw [hF]
    exact hSta a (x ∘ binaryDaughterEndpointEquiv false)
  have hGS (a : UnitTorus) (x : Option (Option (I₂ × Bool)) → UnitTorus) :
      G (fun q => a+x q) = G x := by
    change physicalHeatCumulant P ht (physicalMixedBinarySlots U₂ B)
      ((a+·) ∘ (x ∘ binaryDaughterEndpointEquiv true)) =
      physicalHeatCumulant P ht (physicalMixedBinarySlots U₂ B) (x ∘ binaryDaughterEndpointEquiv true)
    rw [hSlots]
    exact hStaJ j a (x ∘ binaryDaughterEndpointEquiv true)
  have h₁ : Fintype.card (Option I₁) = 1 := by rw [Fintype.card_option,Fintype.card_coe,hEmpty,Finset.card_empty]
  have h₂ : Fintype.card (Option I₂) = 2 := by rw [Fintype.card_option,Fintype.card_coe,hFull]
  have hNF : aritySpatialScale r 1*endpointAnchoredNorm r 8 F = physicalArityProfile P ht V r 8 1 := by
    rw [hF]
    exact physicalOrdinaryBinaryDaughter_profile_eq P ht V false 8 1 h₁ hV hSta
  have hNG := physicalMarkedBinaryDaughter_profile_eq (r := r) P ht U₂ B V J true j 8 2 h₂ hV hJ hSlots (hStaJ j)
  have hLe' : ENNReal.ofReal (scaledCumulantNorm (-2) r (physicalMarkedMixedBinaryAt P ht V J V B K i S)) ≤
      ENNReal.ofReal C*(aritySpatialScale r 1*endpointAnchoredNorm r 8 F)*
      (markedAritySpatialScale r 2*endpointAnchoredNorm r 8 G) := by
    have h := h P hm hr hr₁ hM V J V B i S hV hJ hV hB hVb hJb hVb hBb hFS hGS false
    change _ ≤ ENNReal.ofReal C*(aritySpatialScale r (S.1.card+1)*endpointAnchoredNorm r 8 F)*
      (markedAritySpatialScale r ((hierarchyRemaining i \ S.1).card+1)*endpointAnchoredNorm r 8 G) at h
    have hZero : S.1.card = 0 := congrArg Finset.card hEmpty
    rw [hZero,hFull] at h
    exact h
  change markedAritySpatialScale r 2*endpointAnchoredNorm r 8 G = _ at hNG
  rw [hNF,hNG,mul_assoc] at hLe'
  exact hLe'

set_option maxHeartbeats 2600000 in
theorem exists_physicalMarkedMixedOtherBinary_full_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {m r M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 → 0 ≤ M →
      ∀ (V J A : Ω → UnitTorusOperator) (i : Fin 2)
        (j : Option {k : Fin 2 // k ∈ (markedMixedFullSplit i).1}),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
      let S := markedMixedFullSplit i
      let K := physicalResidualConnector m α (r^2)
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ f, Measurable (fun ω => A ω f)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) → (∀ ω, ‖A ω‖ ≤ M) →
      physicalMixedBinarySlots (fun q : {k : Fin 2 // k ∈ S.1} => U q.1) A =
        physicalOneMarkedSlots V J j →
      (∀ {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (fun _ : I => V) ((a+·) ∘ x) = physicalHeatCumulant P ht (fun _ : I => V) x) →
      (∀ {I : Type} [Fintype I] (j : I) (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) ((a+·) ∘ x) =
          physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) x) →
      ENNReal.ofReal (scaledCumulantNorm (-2) r (physicalMarkedMixedBinaryAt P ht V J A V K i S)) ≤
        ENNReal.ofReal C*(physicalArityProfile P ht V r 8 1*physicalMarkedArityProfile P ht V J r 8 2) := by
  obtain ⟨C,hC,h⟩ := exists_physicalMarkedMixedBinary_norm_le hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r M hm hr hr₁ hM V J A i j ht U S K hV hJ hA hVb hJb hAb hSlots hSta hStaJ
  let I₁ := {k : Fin 2 // k ∈ S.1}
  let I₂ := {k : Fin 2 // k ∈ hierarchyRemaining i \ S.1}
  let U₁ (q : I₁) := U q.1
  let U₂ (q : I₂) := U q.1
  let F := physicalMixedBinaryDaughter P ht U₁ A false
  let G := physicalMixedBinaryDaughter P ht U₂ V true
  have hS : S.1 = hierarchyRemaining i := rfl
  have hEmpty : hierarchyRemaining i \ S.1 = ∅ := by rw [hS,Finset.sdiff_self]
  have hFull : S.1.card = 1 := by rw [hS,hierarchyRemaining_finTwo_eq_singleton,Finset.card_singleton]
  have hG : G = physicalBinaryDaughter (J := I₂) P ht V true :=
    physicalOrdinaryMixedBinaryDaughter_eq P ht U₂ V true (fun q =>
      let h := Finset.mem_sdiff.mp q.2
      (h.2 h.1).elim)
  have hGS (a : UnitTorus) (x : Option (Option (I₂ × Bool)) → UnitTorus) :
      G (fun q => a+x q) = G x := by
    rw [hG]
    exact hSta a (x ∘ binaryDaughterEndpointEquiv true)
  have hFS (a : UnitTorus) (x : Option (Option (I₁ × Bool)) → UnitTorus) :
      F (fun q => a+x q) = F x := by
    change physicalHeatCumulant P ht (physicalMixedBinarySlots U₁ A)
      ((a+·) ∘ (x ∘ binaryDaughterEndpointEquiv false)) =
      physicalHeatCumulant P ht (physicalMixedBinarySlots U₁ A) (x ∘ binaryDaughterEndpointEquiv false)
    rw [hSlots]
    exact hStaJ j a (x ∘ binaryDaughterEndpointEquiv false)
  have h₁ : Fintype.card (Option I₁) = 2 := by rw [Fintype.card_option,Fintype.card_coe,hFull]
  have h₂ : Fintype.card (Option I₂) = 1 := by rw [Fintype.card_option,Fintype.card_coe,hEmpty,Finset.card_empty]
  have hNG : aritySpatialScale r 1*endpointAnchoredNorm r 8 G = physicalArityProfile P ht V r 8 1 := by
    rw [hG]
    exact physicalOrdinaryBinaryDaughter_profile_eq P ht V true 8 1 h₂ hV hSta
  have hNF := physicalMarkedBinaryDaughter_profile_eq (r := r) P ht U₁ A V J false j 8 2 h₁ hV hJ hSlots (hStaJ j)
  have hLe := h P hm hr hr₁ hM V J A V i S hV hJ hA hV hVb hJb hAb hVb hFS hGS true
  change _ ≤ ENNReal.ofReal C*(markedAritySpatialScale r (S.1.card+1)*endpointAnchoredNorm r 8 F)*
    (aritySpatialScale r ((hierarchyRemaining i \ S.1).card+1)*endpointAnchoredNorm r 8 G) at hLe
  have hZero : (hierarchyRemaining i \ S.1).card = 0 := congrArg Finset.card hEmpty
  rw [hFull,hZero] at hLe
  change markedAritySpatialScale r 2*endpointAnchoredNorm r 8 F = _ at hNF
  change ENNReal.ofReal (scaledCumulantNorm (-2) r (physicalMarkedMixedBinaryAt P ht V J A V K i S)) ≤
      ENNReal.ofReal C*(markedAritySpatialScale r 2*endpointAnchoredNorm r 8 F)*
      (aritySpatialScale r 1*endpointAnchoredNorm r 8 G) at hLe
  rw [hNF,hNG,mul_assoc,mul_comm (physicalMarkedArityProfile P ht V J r 8 2)] at hLe
  exact hLe

end FixedMass
