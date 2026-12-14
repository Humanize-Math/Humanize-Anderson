import PAM4D.StochasticCumulantDerivative

/-!
# Exact stochastic cumulant hierarchy for integrated daughter products
-/

open Finset Function MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {Ω Λ V : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype V]
  {P : Measure Ω} [IsProbabilityMeasure P] (μ : Measure Λ) [SigmaFinite μ]
  {B : Ω → ℝ} (hB : ∀ ω, 1 ≤ B ω)
  (hPow : ∀ n : ℕ, Integrable (fun ω ↦ B ω ^ n) P)

noncomputable local instance stochasticConnectorPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

/-- Absolute integrability against fixed sample multipliers allows the
connector integral to pass through the differentiated cumulant slot. -/
theorem momentEnvelopeCumulant_connector_integral (Z : V → momentEnvelopeAlgebra B hB) (i : V)
    (d : momentEnvelopeAlgebra B hB) (F : Λ → momentEnvelopeAlgebra B hB)
    (hI : ∀ q : momentEnvelopeAlgebra B hB,
      Integrable (fun z : Λ × Ω ↦ q.1 z.2 * (F z.1).1 z.2) (μ.prod P))
    (hEq : ∀ ω, d.1 ω = ∫ y, (F y).1 ω ∂μ) :
    finiteMomentCumulant (momentEnvelopeExpectation hPow) (update Z i d) =
      ∫ y, finiteMomentCumulant (momentEnvelopeExpectation hPow) (update Z i (F y)) ∂μ := by
  let E : momentEnvelopeAlgebra B hB →ₗ[ℂ] ℂ := momentEnvelopeExpectation hPow
  obtain ⟨c, q, hRepresentation⟩ := finiteCumulantLinearSlot_finite_expectations E Z i
  have hC (x : momentEnvelopeAlgebra B hB) :
      finiteMomentCumulant E (update Z i x) = ∑ p : Setoid V, c p * E (q p * x) :=
    (finiteCumulantLinearSlot_apply E Z i x).symm.trans (hRepresentation x)
  have hMom (q : momentEnvelopeAlgebra B hB) :
      E (q * d) = ∫ y, E (q * F y) ∂μ := by
    change (∫ ω, q.1 ω * d.1 ω ∂P) = ∫ y, ∫ ω, q.1 ω * (F y).1 ω ∂P ∂μ
    simp_rw [hEq, ← integral_const_mul]
    exact integral_integral_swap (hI q).swap
  change finiteMomentCumulant E (update Z i d) =
    ∫ y, finiteMomentCumulant E (update Z i (F y)) ∂μ
  simp_rw [hC]
  have hParts (p : Setoid V) : Integrable (fun y ↦ c p * E (q p * F y)) μ :=
    ((hI (q p)).integral_prod_left).const_mul (c p)
  rw [integral_finset_sum Finset.univ (fun p _ ↦ hParts p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hMom, integral_const_mul]

/-- The derivative of the actual cumulant, with no bound assumed on the
sample path itself apart from an integrable common moment envelope.
Each retained distribution of the degree has its own two daughters. -/
theorem uvOrderedCumulant_hasDerivAt_connectorSum {I : V → Type*} [∀ i, Fintype (I i)]
    (X Y : V → ℝ → Ω → ℂ) {t ε : ℝ} (hε : 0 < ε)
    (hX : ∀ i r, Measurable (X i r)) (hY : ∀ i, Measurable (Y i t))
    (hBound : ∀ ω r, r ∈ Metric.ball t ε → ∀ i, ‖X i r ω‖ ≤ B ω ∧ ‖Y i r ω‖ ≤ B ω)
    (hd : ∀ ω r, r ∈ Metric.ball t ε → ∀ i, HasDerivAt (fun s ↦ X i s ω) (Y i r ω) r)
    (left right : ∀ i, I i → Λ → momentEnvelopeAlgebra B hB)
    (hI : ∀ i (q : momentEnvelopeAlgebra B hB),
      Integrable (fun z : Λ × Ω ↦ q.1 z.2 * ∑ k, (left i k z.1).1 z.2 * (right i k z.1).1 z.2) (μ.prod P))
    (hEq : ∀ i ω, Y i t ω = ∫ z, ∑ k, (left i k z).1 ω * (right i k z).1 ω ∂μ) :
    let Z (i : V) : momentEnvelopeAlgebra B hB :=
      ⟨X i t, hX i t, 1, zero_le_one, 1, fun ω ↦ by
        simpa only [one_mul, pow_one] using (hBound ω t (Metric.mem_ball_self hε) i).1⟩
    HasDerivAt (fun r ↦ uvOrderedCumulant P (fun i ↦ X i r))
      (∑ i, ∫ z, ∑ k, cumulantConnectorSource (momentEnvelopeExpectation hPow) Z i
        (left i k z) (right i k z) ∂μ) t := by
  intro Z
  let E : momentEnvelopeAlgebra B hB →ₗ[ℂ] ℂ := momentEnvelopeExpectation hPow
  let D (i : V) : momentEnvelopeAlgebra B hB :=
    ⟨Y i t, hY i, 1, zero_le_one, 1, fun ω ↦ by
      simpa only [one_mul, pow_one] using (hBound ω t (Metric.mem_ball_self hε) i).2⟩
  have h := uvOrderedCumulant_hasDerivAt_dominated X Y hε hPow hX hY hBound hd
  apply h.congr_deriv
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hZv (j : V) : (Z j).1 = X j t := rfl
  have hUpdate : (fun j ↦ (update Z i (D i) j).1) = update (fun j ↦ X j t) i (Y i t) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [D]
    · simp [hj, hZv]
  rw [← hUpdate, ← momentEnvelopeExpectation_cumulant hPow]
  let F (z : Λ) := ∑ k, left i k z * right i k z
  have hF (z : Λ) (ω : Ω) : (F z).1 ω = ∑ k, (left i k z).1 ω * (right i k z).1 ω := by
    change ((momentEnvelopeAlgebra B hB).val (∑ k, left i k z * right i k z)) ω = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hFI (q : momentEnvelopeAlgebra B hB) :
      Integrable (fun z : Λ × Ω ↦ q.1 z.2 * (F z.1).1 z.2) (μ.prod P) := by
    simpa only [hF] using hI i q
  have hFE (ω : Ω) : (D i).1 ω = ∫ y, (F y).1 ω ∂μ := by
    simpa only [hF] using hEq i ω
  rw [momentEnvelopeCumulant_connector_integral μ hB hPow Z i (D i) F hFI hFE]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    dsimp only
    have hOne : E 1 = 1 := momentEnvelopeExpectation_one hPow
    change finiteMomentCumulant E (update Z i (∑ k, left i k z * right i k z)) =
      ∑ k, cumulantConnectorSource E Z i (left i k z) (right i k z)
    rw [← finiteCumulantLinearSlot_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      (finiteCumulantLinearSlot_apply E Z i _).trans (finiteCumulant_updated_mul E hOne Z i _ _)

end PAM4D
