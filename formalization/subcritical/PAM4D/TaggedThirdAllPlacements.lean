import PAM4D.TaggedRawProfileDerivative

/-!
# Exact third-profile subtraction over every physical slot placement
-/

open Filter Finset MeasureTheory
open scoped BigOperators

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- The tested leading third profile with both placements of each slot.
The two covariance factors may carry distinct physical labels. -/
def taggedThirdLeadingTested4 (ε : ℝ) (a b : ℝ → Fin 3 → ℂ)
    (ψ : (Fin 5 → PAMTorus L) → ℂ) (t : ℝ) : ℂ :=
  ∑ p : Fin 3 × Bool, (a t p.1 * b t p.1) *
    (∫ z, ψ z ∂taggedFreeThirdRaw4 (taggedHeatClock ε t) p.1 p.2)

/-- The six weighted diagonal attachments in the unsimplified physical
third-cumulant derivative. The multiplier uses the mass of that slot. -/
def taggedThirdDiagonalTestedSource4 (ε : ℝ) (m : Fin 3 → ℂ) (a b : ℝ → Fin 3 → ℂ)
    (ψ : (Fin 5 → PAMTorus L) → ℂ) (t : ℝ) : ℂ :=
  ∑ p : Fin 3 × Bool, Complex.exp (-(m p.1) * (taggedHeatClock ε t : ℂ)) * (a t p.1 * b t p.1) *
    (∫ z, ψ z ∂taggedFreeThirdRawDerivative4 (taggedHeatClock ε t) p.1 p.2)

/-- The correction that remains in the physical third-source after the
six free diagonal terms have canceled. -/
def taggedThirdProfileTestedCorrection4 (ε : ℝ) (m : Fin 3 → ℂ) (a b : ℝ → Fin 3 → ℂ)
    (da db : Fin 3 → ℂ) (ψ : (Fin 5 → PAMTorus L) → ℂ) (t : ℝ) : ℂ :=
  ∑ p : Fin 3 × Bool, ((Complex.exp (-(m p.1) * (taggedHeatClock ε t : ℂ)) - 1) * (a t p.1 * b t p.1) *
    (∫ z, ψ z ∂taggedFreeThirdRawDerivative4 (taggedHeatClock ε t) p.1 p.2) -
    (da p.1 * b t p.1 + a t p.1 * db p.1) * (∫ z, ψ z ∂taggedFreeThirdRaw4 (taggedHeatClock ε t) p.1 p.2))

/-- A tested third-cumulant derivative with the unmodified physical
diagonal attachments implies the exact derivative of the third-profile
defect. All six placements are differentiated and subtracted at once. -/
theorem taggedThirdProfileDefect4_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (m : Fin 3 → ℂ) (ψ : (Fin 5 → PAMTorus L) → ℂ) (hψ : Measurable ψ) {B : ℝ} (hB : ∀ z, ‖ψ z‖ ≤ B)
    {a b : ℝ → Fin 3 → ℂ} {da db : Fin 3 → ℂ} {C : ℝ → ℂ} {other : ℂ}
    (ha : ∀ i, HasDerivAt (fun v => a v i) (da i) t) (hb : ∀ i, HasDerivAt (fun v => b v i) (db i) t)
    (hC : HasDerivAt C (other + taggedThirdDiagonalTestedSource4 ε m a b ψ t) t) :
    HasDerivAt (fun v => C v - taggedThirdLeadingTested4 ε a b ψ v)
      (other + taggedThirdProfileTestedCorrection4 ε m a b da db ψ t) t := by
  have hTerm (p : Fin 3 × Bool) :
      HasDerivAt (fun v => (a v p.1 * b v p.1) * (∫ z, ψ z ∂taggedFreeThirdRaw4 (taggedHeatClock ε v) p.1 p.2))
        ((da p.1 * b t p.1 + a t p.1 * db p.1) * (∫ z, ψ z ∂taggedFreeThirdRaw4 (taggedHeatClock ε t) p.1 p.2) +
          (a t p.1 * b t p.1) * (∫ z, ψ z ∂taggedFreeThirdRawDerivative4 (taggedHeatClock ε t) p.1 p.2)) t :=
    ((ha p.1).mul (hb p.1)).mul (taggedFreeThirdRaw4_test_hasDerivAt hε t p.1 p.2 ψ hψ hB)
  have hSum := HasDerivAt.sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin 3 × Bool))) => hTerm p)
  have h := hC.sub hSum
  convert h using 1
  unfold taggedThirdProfileTestedCorrection4 taggedThirdDiagonalTestedSource4
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

end PAM4D
