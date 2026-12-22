import PAM4D.UVAbsoluteMassMajorant
import PAM4D.UVArityAnchored
import PAM4D.EndpointAnchoredNorm

/-!
# Norm of a positive massless majorant for the actual ultraviolet diagrams
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal NNReal

noncomputable section

namespace PAM4D

variable {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {n : ℕ}
local notation "T" => PAMTorus L

private def uvComplexNormMonoidHom4 : ℂ →* ℂ where
  toFun z := (‖z‖ : ℂ)
  map_one' := by simp
  map_mul' z w := by simp only [norm_mul,Complex.ofReal_mul]

/-- Positive integral over the full diagram, at the same fixed endpoints
as the stochastic cumulant. It bounds every choice of real-ray masses. -/
def uvArityAbsoluteDiagram4 (δ : ℝ) (φ : Coordinates 4 → ℝ)
    (root : V × Bool) (ord : Fin n ≃ OtherEndpoint root) (ℓ : V → ℕ)
    (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) (ζ : Fin n → T) : ℂ :=
  uvOrderedAnchoredDiagramProfile (Sum.inr root) (uvChainExteriorRest ℓ root)
    (ord.trans (uvChainExteriorRest_equiv ℓ root).symm)
    (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ)
    (fun e d => (‖physicalUVDiagramKernel4 L 1 0 δ φ e d‖ : ℂ)) ζ

set_option maxHeartbeats 650000 in
theorem uvArityAbsoluteDiagram4_eq_integral (δ : ℝ) (φ : Coordinates 4 → ℝ)
    (root : V × Bool) (ord : Fin n ≃ OtherEndpoint root) (ℓ : V → ℕ)
    (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) (hp : p.Nodup) (ζ : Fin n → T) :
    let e := uvArityEndpointAt root ord ζ
    uvArityAbsoluteDiagram4 δ φ root ord ℓ p ζ =
      ((∫ a, ‖uvArityDiagramAmplitude4 1 (fun _ => 0) δ (fun v => e (v,false))
        (fun v => e (v,true)) φ ℓ p a‖ : ℝ) : ℂ) := by
  let e := uvArityEndpointAt root ord ζ
  let x (v : V) := e (v,false)
  let z (v : V) := e (v,true)
  have hEndpoints (v : V × Bool) : uvChainEndpoints x z v = e v := by
    rcases v with ⟨v,b⟩
    cases b <;> rfl
  have hRoot : uvChainEndpoints x z root = 0 := by
    rw [hEndpoints]
    simp [e,uvArityEndpointAt]
  change uvArityAbsoluteDiagram4 δ φ root ord ℓ p ζ =
    ((∫ a, ‖uvArityDiagramAmplitude4 1 (fun _ => 0) δ x z φ ℓ p a‖ : ℝ) : ℂ)
  rw [← integral_complex_ofReal]
  change _ = ∫ a, uvComplexNormMonoidHom4 (uvArityDiagramAmplitude4 1 (fun _ => 0) δ x z φ ℓ p a)
  rw [uvArityDiagramIntegral4_eq_anchored_map uvComplexNormMonoidHom4 1 0 δ x z φ ℓ p hp root hRoot]
  unfold uvArityAbsoluteDiagram4 uvOrderedAnchoredDiagramProfile
  congr 1
  funext v
  rw [hEndpoints]
  unfold e uvArityEndpointAt
  rw [dif_neg (uvChainExteriorRest_equiv ℓ root v).2]
  rfl

set_option maxHeartbeats 650000 in
theorem uvArityDiagramIntegral4_real_norm_le_absolute (hL : 1 ≤ L) (m : V → ℂ)
    (hm : ∀ v, 0 ≤ (m v).re) {δ : ℝ} (hδ : 0 < δ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : V × Bool) (ord : Fin n ≃ OtherEndpoint root) (ℓ : V → ℕ)
    (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) (hp : p.Nodup) (ζ : Fin n → T) :
    let e := uvArityEndpointAt root ord ζ
    ‖∫ a, uvArityDiagramAmplitude4 1 m δ (fun v => e (v,false)) (fun v => e (v,true)) φ ℓ p a‖ ≤
      ‖uvArityAbsoluteDiagram4 δ φ root ord ℓ p ζ‖ := by
  let e := uvArityEndpointAt root ord ζ
  let x (v : V) := e (v,false)
  let z (v : V) := e (v,true)
  change ‖∫ a, uvArityDiagramAmplitude4 1 m δ x z φ ℓ p a‖ ≤ _
  rw [uvArityAbsoluteDiagram4_eq_integral δ φ root ord ℓ p hp ζ,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact norm_integral_le_of_norm_le
    (uvArityDiagramAmplitude4_integrable hL (u := 1) (by simp) (by norm_num) (fun _ => 0) hδ x z hφ hc ℓ p).norm
    (.of_forall fun a => uvArityDiagramAmplitude4_real_norm_le_massless m hm δ x z φ ℓ p a)

set_option maxHeartbeats 900000 in
theorem uvArityAbsoluteDiagram4_uniform (P : ℕ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V] {n : ℕ} {δ : ℝ},
      1 ≤ L → 0 < δ → δ ≤ 1 →
      ∀ (root : V × Bool) (ord : Fin n ≃ OtherEndpoint root)
        (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v+1) → Bool) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)),
      letI := uvInsertionOrder ℓ
      p ∈ diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w) →
      (∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root.1 v) →
      let F := uvArityAbsoluteDiagram4 (L := L) δ φ root ord ℓ p
      Integrable F ∧ Integrable (fun ζ => uvExteriorWeight P ζ * ‖F ζ‖) ∧
        uvWeightedL1 volume (uvExteriorWeight P) F ≤ B^(Fintype.card (UVChainInsertion ℓ)+Fintype.card V+p.length) := by
  obtain ⟨C,hC⟩ := physicalUnitChainWickDiagram_bound P (κ := 1) zero_lt_one hφ hc
  refine ⟨max (C : ℝ) 1,le_max_right _ _,?_⟩
  intro L hL V hV n δ hL₁ hδ hδ₁ root ord ℓ w p hp hConn
  letI := uvInsertionOrder ℓ
  let J := physicalUVDiagramKernel4 L 1 0 δ φ
  have hJ : ∀ e, Measurable (J e) := physicalUVDiagramKernel4_measurable hL₁ (by simp) (by norm_num) 0 δ hφ hc
  have hPhysical := @hC L hL 1 0 δ hL₁ (by simp) (by norm_num) (by simp) hδ hδ₁ V hV
    (Classical.decEq _) ℓ (uvInsertionOrder ℓ) (Sum.inr root) _ p hp hConn 0
  have hPos := uvFullDiagramMass_absolute_kernel4 (P : ℝ) (Sum.inr root) (uvChainMandatoryEdges ℓ)
    (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ) J 0
  have hFinite : uvFullDiagramMass volume (P : ℝ) (Sum.inr root) (uvChainMandatoryEdges ℓ)
      (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ) (fun e d => (‖J e d‖ : ℂ)) 0 < ∞ := by
    rw [hPos]
    exact hPhysical.trans_lt ENNReal.coe_lt_top
  have H := uvOrderedAnchoredDiagramProfile_integrable_weighted P (Sum.inr root) (uvChainExteriorRest ℓ root)
    (ord.trans (uvChainExteriorRest_equiv ℓ root).symm)
    (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ)
    (fun e d => (‖J e d‖ : ℂ)) (fun e => Complex.continuous_ofReal.measurable.comp (hJ e).norm) hFinite
  refine ⟨H.1,H.2.1,H.2.2.trans ?_⟩
  rw [hPos]
  have hCast := ENNReal.toReal_le_coe_of_le_coe hPhysical
  rw [NNReal.coe_pow] at hCast
  exact hCast.trans (pow_le_pow_left₀ C.coe_nonneg (le_max_left _ _) _)

end PAM4D
