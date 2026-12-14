import PAM4D.TaggedCovarianceDegreeMass
import PAM4D.TaggedThirdActualBinaryCorrection

/-! Identification of a binary daughter's moving mass with a physical two-slot covariance. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem taggedEndpointCovarianceDaughter4_relative {I E : Type} [Fintype I] (e : Fin 2 ≃ I)
    (f : I×Bool ≃ E) (e₀ : Fin 4 ≃ Fin 2×Bool)
    (X : V → ℕ → T → T → Ω → ℂ) (d : I → V) (n : I → ℕ) :
    wilsonEndpointRelativeProfile (e₀.trans ((e.prodCongr (Equiv.refl Bool)).trans f))
      (fun z => wilsonSlotEndpointFamily (P := P) X d n (z ∘ f)) =
      wilsonEndpointRelativeProfile e₀ (wilsonSlotEndpointFamily (P := P) X (d ∘ e) (n ∘ e)) := by
  funext z
  unfold wilsonEndpointRelativeProfile
  rw [wilsonSlotEndpointFamily_reindex e X d n]
  apply congrArg (wilsonSlotEndpointFamily (P := P) X d n)
  funext j
  simp

set_option maxHeartbeats 850000 in
theorem taggedWilsonLeftDaughter4_relative_eq_covariance [Fintype V] (X : V → ℕ → T → T → Ω → ℂ)
    {M : ℕ} (i : V) (J : Finset V) (hi : i ∉ J) (hJ : J.card = 1)
    (n : ↥(insert i J) → Fin (M+1)) :
    let e := taggedWilsonTwoSlotEquiv4 J hJ
    let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
    let a := wilsonBinarySlotLabel i ∘ e
    let b (v : Fin 2) := n (wilsonBlockInsertEquiv i J hi (e v))
    let f := wilsonLeftEndpointIndex J
    wilsonEndpointRelativeProfile (e₀.trans ((e.prodCongr (Equiv.refl Bool)).trans f))
      (taggedWilsonLeftDegreeProfile4 (P := P) X i J n) =
      wilsonEndpointRelativeProfile e₀ (wilsonSlotEndpointFamily (P := P) X a (fun v => (b v:ℕ))) := by
  intro e e₀ a b f
  rw [taggedWilsonLeftDegreeProfile4_endpoint X i J hi n]
  exact taggedEndpointCovarianceDaughter4_relative e f e₀ X (wilsonBinarySlotLabel i)
    (fun v => (n (wilsonBlockInsertEquiv i J hi v):ℕ))

set_option maxHeartbeats 850000 in
theorem taggedWilsonRightDaughter4_relative_eq_covariance [Fintype V] (X : V → ℕ → T → T → Ω → ℂ)
    {M : ℕ} (i : V) (J : Finset V) (hi : i ∉ J) (hJ : J.card = 1)
    (n : ↥(insert i J) → Fin (M+1)) :
    let e := taggedWilsonTwoSlotEquiv4 J hJ
    let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
    let a := wilsonBinarySlotLabel i ∘ e
    let b (v : Fin 2) := n (wilsonBlockInsertEquiv i J hi (e v))
    let f := wilsonRightEndpointIndex J
    wilsonEndpointRelativeProfile (e₀.trans ((e.prodCongr (Equiv.refl Bool)).trans f))
      (taggedWilsonRightDegreeProfile4 (P := P) X i J n) =
      wilsonEndpointRelativeProfile e₀ (wilsonSlotEndpointFamily (P := P) X a (fun v => (b v:ℕ))) := by
  intro e e₀ a b f
  rw [taggedWilsonRightDegreeProfile4_endpoint X i J hi n]
  exact taggedEndpointCovarianceDaughter4_relative e f e₀ X (wilsonBinarySlotLabel i)
    (fun v => (n (wilsonBlockInsertEquiv i J hi v):ℕ))

end PAM4D
