import PAM4D.WilsonRetainedSourceAggregation
import PAM4D.TaggedRootedCovariance

/-!
# Finite arity cap over all physical mass labels
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {Ω A : Type} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonFiniteArityNorm (r : ℝ) (p M : ℕ) (X : A → ℕ → T → T → Ω → ℂ) (k : ℕ) : ℝ≥0∞ :=
  ⨆ d : Fin k → A, ∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M,
    wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (n v : ℕ))

theorem wilsonSlotEndpointFamily_reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (X : A → ℕ → T → T → Ω → ℂ) (d : J → A) (n : J → ℕ) (z : I × Bool → T) :
    wilsonSlotEndpointFamily (P := P) X (d ∘ e) (n ∘ e) z =
      wilsonSlotEndpointFamily (P := P) X d n (z ∘ (e.prodCongr (Equiv.refl Bool)).symm) := by
  unfold wilsonSlotEndpointFamily wilsonEndpointFamily
  rw [← uvOrderedCumulant_reindex e]
  congr 1
  funext i
  simp

set_option maxHeartbeats 650000 in
theorem wilsonFiniteArityNorm_bound {I : Type} [Fintype I] (root : I) (r : ℝ) (p M : ℕ)
    (X : A → ℕ → T → T → Ω → ℂ) (d : I → A)
    (hReg : ∀ (ℓ : Fin (Fintype.card I) → A) (n : Fin (Fintype.card I) → ℕ),
      let F := wilsonSlotEndpointFamily (P := P) X ℓ n
      Measurable F ∧ ∀ a z, F (fun j ↦ a + z j) = F z) :
    (∑ n ∈ wilsonRetainedSlotDegrees I M,
      wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (n v : ℕ))) ≤
      wilsonFiniteArityNorm (P := P) r p M X (Fintype.card I) := by
  let k := Fintype.card I
  let e : I ≃ Fin k := Fintype.equivFin I
  let ℓ : Fin k → A := d ∘ e.symm
  have hD : ℓ ∘ e = d := funext (fun i ↦ congrArg d (Equiv.symm_apply_apply e i))
  let F (d₀ : Fin k → Fin (M + 1)) := wilsonSlotEndpointNorm (P := P) r p X ℓ (fun v ↦ (d₀ v : ℕ))
  let F₀ (d₀ : I → Fin (M + 1)) := wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (d₀ v : ℕ))
  have hEq (n : Fin k → Fin (M + 1)) : F₀ (n ∘ e) = F n := by
    unfold F₀ F wilsonSlotEndpointNorm
    rw [← hD]
    let f := wilsonSlotEndpointFamily (P := P) X ℓ (fun j ↦ (n j : ℕ))
    have hF : wilsonSlotEndpointFamily (P := P) X (ℓ ∘ e) (fun v ↦ ((n ∘ e) v : ℕ)) =
        (fun z ↦ f (z ∘ (e.prodCongr (Equiv.refl Bool)).symm)) :=
      funext (wilsonSlotEndpointFamily_reindex e X ℓ (fun v ↦ (n v : ℕ)))
    obtain ⟨hM, hS⟩ := hReg ℓ (fun j ↦ (n j : ℕ))
    rw [hF, endpointAnchoredNorm_reindex (root,false) (e.prodCongr (Equiv.refl Bool)) r p f hM hS,
      Fintype.card_fin]
  have hSum := wilsonRetainedSlotDegrees_sum_relabel M e F₀
  change (∑ n ∈ wilsonRetainedSlotDegrees I M, F₀ n) ≤ _
  rw [← hSum]
  simp_rw [hEq]
  exact le_iSup (fun d : Fin k → A ↦ ∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M,
    wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (n v : ℕ))) ℓ

end PAM4D
