import PAM4D.UVArityAnchored

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal Polynomial ContinuousMap

noncomputable section

namespace PAM4D

variable {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {n : ℕ}

/-- Read the same prescribed exterior coordinates for every word length. -/
def uvArityEndpointAt (root : V × Bool) (ord : Fin n ≃ {e : V × Bool // e ≠ root})
    (ζ : Fin n → PAMTorus L) (e : V × Bool) : PAMTorus L :=
  if h : e = root then 0 else ζ (ord.symm ⟨e,h⟩)

/-- The signed anchored diagram in the specified order of the exterior labels. -/
def uvArityOrderedPhysicalDiagram4 (u m : ℂ) (δ : ℝ) (φ : Coordinates 4 → ℝ)
    (root : V × Bool) (ord : Fin n ≃ {e : V × Bool // e ≠ root}) (ℓ : V → ℕ)
    (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) (ζ : Fin n → PAMTorus L) : ℂ :=
  uvOrderedAnchoredDiagramProfile (Sum.inr root) (uvChainExteriorRest ℓ root)
    (ord.trans (uvChainExteriorRest_equiv ℓ root).symm)
    (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ)
    (physicalUVDiagramKernel4 L u m δ φ) ζ

theorem uvArityOrderedPhysicalDiagram4_weighted_le (P : ℕ) (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (δ : ℝ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : V × Bool) (ord : Fin n ≃ {e : V × Bool // e ≠ root}) (ℓ : V → ℕ)
    (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    (∫⁻ ζ : Fin n → PAMTorus L, ENNReal.ofReal (uvExteriorWeight P ζ) *
      ‖uvArityOrderedPhysicalDiagram4 u m δ φ root ord ℓ p ζ‖ₑ) ≤
      uvFullDiagramMass volume (P : ℝ) (Sum.inr root) (uvChainMandatoryEdges ℓ)
        (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ) (physicalUVDiagramKernel4 L u m δ φ) 0 :=
  uvOrderedAnchoredDiagramProfile_weighted_le P (Sum.inr root) (uvChainExteriorRest ℓ root)
    (ord.trans (uvChainExteriorRest_equiv ℓ root).symm)
    (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ)
    (physicalUVDiagramKernel4 L u m δ φ) (physicalUVDiagramKernel4_measurable hL hu huRe m δ hφ hc)

/-- The connected physical integral at the ordered endpoints is a sum of the
    anchored graph profiles, keeping the exterior coordinate order fixed. -/
theorem uvArityConnectedPhysicalWord4_eq_orderedAnchored (hL : 1 ≤ L) {u : ℂ} (hu : ‖u‖ = 1)
    (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : V × Bool) (ord : Fin n ≃ {e : V × Bool // e ≠ root}) (ζ : Fin n → PAMTorus L)
    (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool) (pairOrder : LinearOrder (UVChainInsertion ℓ)) :
    letI := pairOrder
    let endpoint := uvArityEndpointAt root ord ζ
    uvArityConnectedPhysicalWord4 u (fun _ => m) δ (fun v => endpoint (v,false)) (fun v => endpoint (v,true))
      φ root.1 ℓ w pairOrder =
      ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
          (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root.1 v),
        uvArityOrderedPhysicalDiagram4 u m δ φ root ord ℓ p ζ := by
  letI := pairOrder
  let endpoint := uvArityEndpointAt root ord ζ
  let x (v : V) := endpoint (v,false)
  let z (v : V) := endpoint (v,true)
  change uvArityConnectedPhysicalWord4 u (fun _ => m) δ x z φ root.1 ℓ w pairOrder = _
  rw [uvArityConnectedPhysicalWord4_eq_sum_integrals hL hu huRe (fun _ => m) hδ x z hφ hc root.1 ℓ w pairOrder]
  apply sum_congr rfl
  intro p hp
  have hEndpoints (e : V × Bool) : uvChainEndpoints x z e = endpoint e := by
    rcases e with ⟨v,b⟩
    cases b <;> rfl
  have hRoot : uvChainEndpoints x z root = 0 := by
    rw [hEndpoints]
    simp [endpoint, uvArityEndpointAt]
  have hNodup := (diagramWickMatchingLists_nodup_endpoints (mem_filter.mp hp).1).1
  rw [uvArityDiagramIntegral4_eq_anchored u m δ x z φ ℓ p hNodup root hRoot]
  unfold uvArityOrderedPhysicalDiagram4 uvOrderedAnchoredDiagramProfile
  congr 1
  funext v
  rw [hEndpoints]
  exact dif_neg (uvChainExteriorRest_equiv ℓ root v).2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

/-- Physically anchored form of the all-arity coefficient cumulant. Each
    operator uses the ordered exterior variables subsequently integrated
    in the weighted graph estimates. -/
theorem uvAritySmoothedCoefficient_cumulant_orderedAnchored (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (root : V × Bool) (ord : Fin n ≃ {e : V × Bool // e ≠ root}) (ζ : Fin n → PAMTorus L)
    (f : V → C(PAMTorus L, ℂ))
    (hf : ∀ v a, f v a = (compactTorusHeat4 L δ (uvArityEndpointAt root ord ζ (v,true) - a) : ℂ))
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ)
    (pairOrder : ∀ ℓ : V → ℕ, LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder) :
    uvOrderedCumulant P (fun v ω => uvAritySmoothedCoefficient4 hδ hu huRe m (G v) (Q v) (M v) (r v)
      (A ω) (f v) (uvArityEndpointAt root ord ζ (v,false))) =
      ∑ a : ∀ v, UVWordIndex (M v),
        (∏ v, uvArityWordCoefficient (G v) (Q v) (r v) (a v)) *
          (let ℓ (v : V) := ((a v).1 : ℕ)
           letI := pairOrder ℓ
           ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ (fun v => (a v).2))).filter
               (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root.1 v),
             uvArityOrderedPhysicalDiagram4 u m δ φ root ord ℓ p ζ) := by
  rw [uvAritySmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA hu huRe (fun _ => m) hδ
    (fun v => uvArityEndpointAt root ord ζ (v,false)) (fun v => uvArityEndpointAt root ord ζ (v,true))
    f hf hG hQ M r root.1 pairOrder]
  apply sum_congr rfl
  intro a ha
  congr 1
  exact uvArityConnectedPhysicalWord4_eq_orderedAnchored hL hu huRe m hδ hφ hc root ord ζ
    (fun v => (a v).1) (fun v => (a v).2) (pairOrder (fun v => (a v).1))

end PAM4D
