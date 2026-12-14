import PAM4D.UVRetainedEntryIdentification
import PAM4D.UVBareEntryDiagonal

/-! The ordered one-point UV estimate for the actual sampled noise. -/

open Finset MeasureTheory Polynomial
open scoped BigOperators Classical Polynomial ContinuousMap

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The retained entry agrees with the grouped ordered Wick profile on
any joint continuous version of the periodized Gaussian samples. -/
theorem uvArityRetainedWhiteEntry4_eq_ordered_of_version {L : ℝ} [Fact (0 < L)]
    [IsProbabilityMeasure P] (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (root : Fin k × Bool) (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root})
    {G Q : ℂ[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q) {M n : ℕ} (hn : n ≤ M) :
    uvArityRetainedWhiteEntry4 (P := P) hu huRe m hδ root ord G Q M n A =
      uvOrderedUVEntryCoeff4 u m δ φ root ord G Q M n := by
  funext ζ
  let F (ℓ : Fin k → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :=
    uvArityOrderedPhysicalDiagram4 u m δ φ root ord ℓ p ζ
  have hFirst := uvAritySmoothedCoefficient_totalDegree_orderedAnchored hL W hφ hc
      hφM hB ξ hξ hVersion A hA hu huRe m hδ root ord ζ
      (fun v => uvArityRightHeatProfile4 hδ (uvArityEndpointAt root ord ζ (v,true))) (fun _ _ => rfl)
      (fun _ => hG) (fun _ => hQ) (fun _ => M) n
  refine hFirst.trans (Eq.trans ?_ ((uvCommonDegree_word_sum_eq_grouped M k n hn root.1 hG hQ F).trans
    (uvOrderedGroupedCoeff_eq_retainedUVEntryCoeff4 u m δ φ root ord G Q M n ζ)))
  apply sum_congr
  · ext a
    simp only [mem_univ]
  · intro a ha
    congr 1
    dsimp only
    refine sum_congr ?_ (fun _ _ => rfl)
    let ℓ (v : Fin k) := ((a v).1 : ℕ)
    letI := uvInsertionOrder ℓ
    let I := List (UVChainInsertion ℓ × UVChainInsertion ℓ)
    let s := diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ (fun v => (a v).2))
    let C (D : DecidableEq (Fin k)) (p : I) := ∀ v, UVReach
      (@diagramWickProjectedEdges (UVChainInsertion ℓ) (Fin k) D Sigma.fst p) root.1 v
    have hFilt (D₁ D₂ : DecidableEq (Fin k)) (d₁ : DecidablePred (C D₁)) (d₂ : DecidablePred (C D₂)) :
        @Finset.filter I (C D₁) d₁ s = @Finset.filter I (C D₂) d₂ s := by
      cases Subsingleton.elim D₁ D₂
      cases Subsingleton.elim d₁ d₂
      rfl
    exact hFilt (Classical.decEq _) (instDecidableEqFin k) _ _

/-- The mass of the stochastic one-point UV entry plus the bare
coefficient is bounded by the summed Gaussian and multi-bare remainder. -/
theorem uvArityRetainedWhiteEntry4_bareMass_bound [IsProbabilityMeasure P]
    (Pwt : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ}
      (_hL : 1 ≤ L) (hu : ‖u‖ = 1) (hκu : κ ≤ u.re), 0 ≤ (m * u).re →
      ∀ (hδ : 0 < δ), δ ≤ 1 →
      ∀ (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {B : ℝ}
        (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
        (ξ : PAMTorus L → Ω → ℝ), Measurable (Function.uncurry ξ) →
        (∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a)) →
        ∀ (A : Ω → C(PAMTorus L, ℂ)), (∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ)) →
        ∀ (M : ℕ), 2 ≤ M →
        ∀ (root : Fin 1 × Bool) (ord : Fin 1 ≃ {e : Fin 1 × Bool // e ≠ root}) (g : ℂ) (Q : ℂ[X]),
          VanishesBelow 2 Q →
        ∀ {h q : ℝ}, ‖g‖ ^ 2 ≤ h → uvTruncatedCoefficientL1 M Q ≤ q →
          C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
          (∑ n ∈ range (M + 1), ‖(∫ ζ : Fin 1 → PAMTorus L,
            uvArityRetainedWhiteEntry4 (P := P) hu (hκ.trans_le hκu) m hδ root ord
              (monomial 1 g) Q M n A ζ) + Q.coeff n‖) ≤ 4 * C ^ 4 * (h + q ^ 2) := by
  obtain ⟨C, hC, hMass⟩ := uvOrderedUVEntryCoeff4_bareMass_bound Pwt hκ hφ hc
  refine ⟨C, hC, ?_⟩
  intro L hL₀ u m δ hL hu hκu hm hδ hδ₁ W B hφM hB ξ hξ hVersion A hA M hM root ord g Q hQ
    h q hg hq hSmall hBare
  have hG : VanishesBelow 1 (monomial 1 g) := fun r hr => coeff_monomial_of_ne _ (Nat.ne_of_gt hr)
  convert hMass hL hu hκu hm hδ hδ₁ M hM root ord g Q hg hq hSmall hBare using 1
  apply sum_congr rfl
  intro n hn
  rw [uvArityRetainedWhiteEntry4_eq_ordered_of_version hL W hφ hc hφM hB ξ hξ hVersion A hA
    hu (hκ.trans_le hκu) m hδ root ord hG hQ (by have := mem_range.mp hn; omega)]

end PAM4D
