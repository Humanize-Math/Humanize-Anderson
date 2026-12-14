import PAM4D.TaggedThirdSignedSource

/-! Exact cancellation of the six massive covariance-diagonal attachments. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 3 × Bool → T)
local instance taggedSignedIdentificationFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

def taggedThirdWilsonDiagonalTerm4 (X : Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (δ r : ℝ) (H : Fin 3 → T → ℂ) (i : Fin 3) (J : WilsonEndpointSplit i)
    (hJ₁ : J.1.card = 1) (hJ₂ : (hierarchyRemaining i \ J.1).card = 1)
    (w : TaggedBinaryDegreeIndex M i) (z : Z) : ℂ :=
  let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
  let e₁ := e₀.trans (((taggedWilsonTwoSlotEquiv4 J.1 hJ₁).prodCongr (Equiv.refl Bool)).trans
    (wilsonLeftEndpointIndex J.1))
  let e₂ := e₀.trans (((taggedWilsonTwoSlotEquiv4 (hierarchyRemaining i \ J.1) hJ₂).prodCongr (Equiv.refl Bool)).trans
    (wilsonRightEndpointIndex (hierarchyRemaining i \ J.1)))
  let F := taggedWilsonLeftDegreeProfile4 (P := P) X i J.1 (taggedBinaryDegreePair M i J.1 w).1
  let G := taggedWilsonRightDegreeProfile4 (P := P) X i (hierarchyRemaining i \ J.1) (taggedBinaryDegreePair M i J.1 w).2
  let F₀ := taggedWilsonCovarianceDiagonal4 e₁ (δ*r^2) (∫ x, wilsonEndpointRelativeProfile e₁ F x)
  let G₀ := taggedWilsonCovarianceDiagonal4 e₂ (δ*r^2) (∫ x, wilsonEndpointRelativeProfile e₂ G x)
  endpointBinarySource F₀ G₀ (H i) (z ∘ wilsonBinaryExteriorIndex i J.1 (Finset.mem_powerset.mp J.2))

set_option maxHeartbeats 850000 in
theorem taggedThirdWilsonBinaryCorrection4_eq_sub (X : Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (δ r : ℝ) (H : Fin 3 → T → ℂ) (i : Fin 3) (J : WilsonEndpointSplit i)
    (hJ₁ : J.1.card = 1) (hJ₂ : (hierarchyRemaining i \ J.1).card = 1)
    (w : TaggedBinaryDegreeIndex M i) (z : Z) :
    taggedThirdWilsonBinaryCorrection4 (P := P) X M δ r H i J hJ₁ hJ₂ w z =
      wilsonCompleteBinaryTerm (P := P) X H (fun v => (w.1 v:ℕ)) i w.2 J z -
        taggedThirdWilsonDiagonalTerm4 (P := P) X M δ r H i J hJ₁ hJ₂ w z := by
  unfold taggedThirdWilsonBinaryCorrection4 taggedThirdWilsonDiagonalTerm4
  rw [taggedWilsonLeftDegreeProfile4_binary X M i J w,taggedWilsonRightDegreeProfile4_binary X M i J w]
  rfl

set_option maxHeartbeats 850000 in
/-- The source used by the weighted estimate is literally the full
actual hierarchy split minus the covariance-diagonal products. -/
theorem taggedThirdSignedEndpointSource4_eq_sub (X : Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (δ r : ℝ) (H : Fin 3 → T → ℂ) (n : Fin 3 → Fin (M+1)) (z : Z) :
    taggedThirdSignedEndpointSource4 (P := P) X M δ r H n z =
      wilsonCompleteConnectorSum (P := P) X H (fun v => (n v:ℕ)) z -
        ∑ i, ∑ j : WilsonDegreeSplit (fun v => (n v:ℕ)) i, ∑ J : WilsonEndpointSplit i,
          if h : J.1.card = 1 then
            taggedThirdWilsonDiagonalTerm4 (P := P) X M δ r H i J h
              (taggedThird_binary22_complement_card4 i J h) ⟨n,j⟩ z
          else 0 := by
  rw [wilsonCompleteConnectorSum_third_split]
  unfold taggedThirdSignedEndpointSource4 taggedThirdBinary22EndpointSource4
  rw [add_sub_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro J _
  by_cases h : J.1.card = 1
  · simp only [dif_pos h,if_pos h,taggedThirdWilsonBinaryCorrection4_eq_sub]
  · simp only [dif_neg h,if_neg h,sub_zero]

end PAM4D
