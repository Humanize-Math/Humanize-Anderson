import PAM4D.TaggedThirdSignedIdentification
import PAM4D.TaggedDaughterRelativeMass
import PAM4D.TaggedThirdDiagonalRetained

/-! Identification of each removed diagonal source with the anchored raw derivative profile. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local instance taggedDiagonalGeometryFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

set_option maxHeartbeats 850000 in
theorem taggedThirdWilsonDiagonalTerm4_relative_eq_rawDerivative (X : Fin 3 → ℕ → T → T → Ω → ℂ)
    (M : ℕ) {δ r : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2) (hr : 0 < r)
    (m : Fin 3 → ℂ) (i : Fin 3) (flip : Bool) (w : TaggedBinaryDegreeIndex M i) (z : Fin 5 → T) :
    let J := taggedThirdBinarySplit4 i flip
    let h₁ : J.1.card = 1 := Finset.card_singleton _
    let h₂ := taggedThird_binary22_complement_card4 i J h₁
    let a := (taggedBinaryDegreePair M i J.1 w).1
    let b := (taggedBinaryDegreePair M i J.1 w).2
    let F := taggedWilsonLeftDegreeProfile4 (P := P) X i J.1 a
    let G := taggedWilsonRightDegreeProfile4 (P := P) X i (hierarchyRemaining i \ J.1) b
    Continuous F → Continuous G →
    (∀ x y, F (fun j => x+y j) = F y) → (∀ x y, G (fun j => x+y j) = G y) →
    taggedThirdWilsonDiagonalTerm4 (P := P) X M δ r (fun i => taggedMixed22Head4 δ r (m i)) i J h₁ h₂ w
      (Fin.cons (α := fun _ => T) 0 z ∘ taggedThirdCompleteEndpointOrder4.symm) =
      (Complex.exp (-(m i)*(r^2:ℝ)) *
        compactRelativeMeasureSmoothing4 L (δ*r^2) (taggedFreeThirdRawDerivative4 (r^2) i flip) (fun _ => 1) z) *
        taggedDaughterMassProduct4 (P := P) X (fun v => (w.1 v:ℕ)) i w.2.1.1 w.2.1.2 J.1 := by
  intro J h₁ h₂ a b F G hFC hGC hFS hGS
  let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
  let eL := e₀.trans (((taggedWilsonTwoSlotEquiv4 J.1 h₁).prodCongr (Equiv.refl Bool)).trans
    (wilsonLeftEndpointIndex J.1))
  let eR := e₀.trans (((taggedWilsonTwoSlotEquiv4 (hierarchyRemaining i \ J.1) h₂).prodCongr (Equiv.refl Bool)).trans
    (wilsonRightEndpointIndex (hierarchyRemaining i \ J.1)))
  let a₀ := ∫ x, wilsonEndpointRelativeProfile eL F x
  let b₀ := ∫ x, wilsonEndpointRelativeProfile eR G x
  have h := taggedThirdWilsonDiagonal4_eq_rawDerivative hδ hδh hr (m i) a₀ b₀ i flip z eL eR
  have hab : a₀*b₀ = taggedDaughterMassProduct4 (P := P) X (fun v => (w.1 v:ℕ)) i w.2.1.1 w.2.1.2 J.1 := by
    unfold a₀ b₀
    rw [taggedEndpointRelativeMass_eq_port eL F hFC hFS,taggedEndpointRelativeMass_eq_port eR G hGC hGS]
    unfold F G a b
    rw [taggedWilsonLeftDegreeProfile4_binary X M i J w,taggedWilsonRightDegreeProfile4_binary X M i J w]
    rfl
  exact h.trans (by rw [hab,mul_comm])

end PAM4D
