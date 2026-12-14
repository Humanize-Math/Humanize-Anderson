import PAM4D.UVArityCoefficients

open Finset MeasureTheory
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]

/-- The spatial integrand of one pairing of the true ordered-chain insertions. -/
def uvArityDiagramAmplitude4 (u : ℂ) (m : V → ℂ) (δ : ℝ) (x z : V → PAMTorus L)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (a : ∀ v, Fin (ℓ v + 1) → PAMTorus L) : ℂ :=
  (∏ v, uvPhysicalChainHeatAmplitude4 L u (m v) δ (x v) (z v) (ℓ v) (a v)) *
    (p.map (fun e => physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod

/-- Each individual Wick diagram is integrable at all exterior positions.
    This permits exchanging the connected sum and the insertion integral. -/
theorem uvArityDiagramAmplitude4_integrable (hL : 1 ≤ L) {u : ℂ} (hu : ‖u‖ = 1)
    (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ) (x z : V → PAMTorus L)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    Integrable (uvArityDiagramAmplitude4 u m δ x z φ ℓ p) := by
  let Z := ∀ v, Fin (ℓ v + 1) → PAMTorus L
  let A (a : Z) := ∏ v, uvPhysicalChainHeatAmplitude4 L u (m v) δ (x v) (z v) (ℓ v) (a v)
  let C (a : Z) (e : UVChainInsertion ℓ × UVChainInsertion ℓ) :=
    physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2)
  have hA : Integrable A := Integrable.fintype_prod_dep (fun v =>
    uvPhysicalChainHeatAmplitude4_integrable L hu huRe (m v) hδ (x v) (z v) (ℓ v))
  have hCov : Measurable (physicalUVCovariance4 L φ) := periodizedMollifierCorrelation_measurable hL
    (Complex.continuous_ofReal.comp hφ) (hc.comp_left Complex.ofReal_zero)
  obtain ⟨B, _, hB, _, hUniform⟩ := periodizedMollifierCorrelation_unit_bounds
    (Complex.continuous_ofReal.comp hφ) (hc.comp_left Complex.ofReal_zero) 0
  have hC (e : UVChainInsertion ℓ × UVChainInsertion ℓ) : Measurable (fun a => C a e) :=
    hCov.comp (((measurable_pi_apply e.1.2).comp (measurable_pi_apply e.1.1)).sub
      ((measurable_pi_apply e.2.2).comp (measurable_pi_apply e.2.1)))
  have hCprod (l : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
      Measurable (fun a : Z => (l.map (C a)).prod) ∧
        ∀ a : Z, ‖(l.map (C a)).prod‖ ≤ B ^ l.length := by
    induction l with
    | nil => simp
    | cons e l ih =>
      refine ⟨(hC e).mul ih.1, fun a => ?_⟩
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
      exact mul_le_mul ((hUniform hL).1 _) (ih.2 a) (norm_nonneg _) hB
  have hBound : Integrable (fun a : Z => ‖A a‖ * B ^ p.length) :=
    hA.norm.mul_const _
  exact hBound.mono' (hA.aestronglyMeasurable.mul (hCprod p).1.aestronglyMeasurable)
    (.of_forall fun a => by
      change ‖A a * (p.map (C a)).prod‖ ≤ ‖A a‖ * B ^ p.length
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hCprod p).2 a) (norm_nonneg _))

/-- Pull the finite connected pairing sum outside the insertion integral. -/
theorem uvArityConnectedPhysicalWord4_eq_sum_integrals (hL : 1 ≤ L) {u : ℂ} (hu : ‖u‖ = 1)
    (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ) (x z : V → PAMTorus L)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) :
    letI := ord
    uvArityConnectedPhysicalWord4 u m δ x z φ root ℓ w ord =
      ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
          (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
        ∫ a, uvArityDiagramAmplitude4 u m δ x z φ ℓ p a := by
  letI := ord
  rw [← integral_finset_sum _ (fun p _ => uvArityDiagramAmplitude4_integrable hL hu huRe m hδ x z hφ hc ℓ p)]
  unfold uvArityConnectedPhysicalWord4
  simp only [uvArityDiagramAmplitude4, mul_sum]

end PAM4D
