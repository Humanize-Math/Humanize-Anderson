import PAM4D.WilsonCouplingContinuity

/-! Uniform retained bare budget along the actual numerical homotopy. -/

open Function MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [Fintype V] [Nonempty V] {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T, ℂ) →L[ℂ] C(T, ℂ)

def wilsonBareCap (A : Ω → C(T, ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : V → Op) (g ε : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ uvTruncatedCoefficientL1 N
    (ε ^ 2 • stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N (K i) g))

theorem wilsonBareCap_homotopy_continuous (A : Ω → C(T, ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : V → Op) (g ε : ℝ) :
    Continuous (fun v ↦ wilsonBareCap A hAM hMom N K (v * g) ε) := by
  unfold wilsonBareCap
  exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ ↦
    stochasticNormalizedBarePolynomial_coefficientL1_continuous A hAM hMom N (K i) g (ε^2))

@[simp] theorem wilsonBareCap_zero (A : Ω → C(T, ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : V → Op) (ε : ℝ) : wilsonBareCap A hAM hMom N K 0 ε = 0 := by
  simp [wilsonBareCap, stochasticNormalizedBarePolynomial_zero_coupling, uvTruncatedCoefficientL1]

theorem wilsonBareCap_label_le (A : Ω → C(T, ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : V → Op) (g ε : ℝ) (i : V) :
    uvTruncatedCoefficientL1 N (ε ^ 2 • stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N (K i) g) ≤
      wilsonBareCap A hAM hMom N K g ε := by
  unfold wilsonBareCap
  exact Finset.le_sup' (fun j ↦ uvTruncatedCoefficientL1 N
    (ε ^ 2 • stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N (K j) g)) (Finset.mem_univ i)

end PAM4D
