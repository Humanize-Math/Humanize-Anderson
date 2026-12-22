import PAM4D.UVSectorArityGraph

/-!
# Complete weighted ultraviolet profiles for independently rotated chains
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal NNReal

noncomputable section
namespace PAM4D

variable {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def uvAritySectorAnchoredDiagram4 (u m : V → ℂ) (δ : ℝ) (φ : Coordinates 4 → ℝ)
    {ℓ : V → ℕ} (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (root : V × Bool) (a : UVDiagramFreeVertex (Sum.inr root : UVChainVertex ℓ) → T) : ℂ :=
  let b := uvAnchoredAssign (Sum.inr root : UVChainVertex ℓ) 0 a
  let J (e : UVChainVertex ℓ × UVChainVertex ℓ) :=
    physicalUVDiagramKernel4 L (u (uvChainSlot ℓ e.1)) (m (uvChainSlot ℓ e.1)) δ φ
  (∏ e ∈ uvChainMandatoryEdges ℓ, J e (uvChainEdgeKind ℓ e) (b e.1-b e.2)) *
    ∏ e ∈ uvChainCovarianceEdges ℓ p, J e .covariance (b e.1-b e.2)

theorem uvAritySectorAnchoredDiagram4_measurable (hL : 1 ≤ L) (u m : V → ℂ)
    (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) (δ : ℝ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {ℓ : V → ℕ} (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (root : V × Bool) : Measurable (uvAritySectorAnchoredDiagram4 (L := L) u m δ φ p root) := by
  let r : UVChainVertex ℓ := Sum.inr root
  let X := UVDiagramFreeVertex r → T
  have hCoord (v : UVChainVertex ℓ) : Measurable (fun a : X ↦ uvAnchoredAssign r 0 a v) := by
    by_cases h : v = r
    · simpa only [uvAnchoredAssign,dif_pos h] using measurable_const
    · simpa only [uvAnchoredAssign,dif_neg h] using measurable_pi_apply (⟨v,h⟩ : UVDiagramFreeVertex r)
  have hEdge (e : UVChainVertex ℓ × UVChainVertex ℓ) (k : UVDiagramEdge) :
      Measurable (fun a : X ↦ physicalUVDiagramKernel4 L (u (uvChainSlot ℓ e.1))
        (m (uvChainSlot ℓ e.1)) δ φ k (uvAnchoredAssign r 0 a e.1-uvAnchoredAssign r 0 a e.2)) :=
    (physicalUVDiagramKernel4_measurable hL (hu _) (huRe _) (m _) δ hφ hc k).comp
      ((hCoord e.1).sub (hCoord e.2))
  unfold uvAritySectorAnchoredDiagram4
  exact (Finset.measurable_prod _ (fun e _ ↦ hEdge e _)).mul
    (Finset.measurable_prod _ (fun e _ ↦ hEdge e _))

set_option maxHeartbeats 650000 in
theorem uvAritySectorDiagramIntegral4_eq_anchored (u m : V → ℂ) (δ : ℝ) (x z : V → T)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (hp : p.Nodup) (root : V × Bool) (hRoot : uvChainEndpoints x z root = 0) :
    (∫ a, uvAritySectorDiagramAmplitude4 u m δ x z φ ℓ p a) =
      ∫ a : UVChainInterior ℓ root → T,
        uvAritySectorAnchoredDiagram4 u m δ φ p root
          ((MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : UVDiagramFreeVertex (Sum.inr root : UVChainVertex ℓ) ↦ T)
            (uvChainExteriorRest ℓ root)).symm
            ((fun v ↦ uvChainEndpoints x z (uvChainExteriorRest_equiv ℓ root v).1),a)) := by
  let A := UVChainVertex ℓ
  let rt : A := Sum.inr root
  let ext := uvChainExteriorRest ℓ root
  let e := uvChainAnchoredInteriorCoordinates (L := L) ℓ root
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UVDiagramFreeVertex rt ↦ T) ext
  let ζ (v : Subtype ext) := uvChainEndpoints x z (uvChainExteriorRest_equiv ℓ root v).1
  let F (a : UVChainInterior ℓ root → T) := uvAritySectorAnchoredDiagram4 u m δ φ p root (split.symm (ζ,a))
  change _ = ∫ a, F a
  rw [← (uvChainAnchoredInteriorCoordinates_volume_preserving (L := L) ℓ root).integral_comp' F]
  apply integral_congr_ae
  exact .of_forall fun a ↦ by
    let b := split.symm (ζ,e a)
    have hAssign : uvAnchoredAssign rt 0 b = uvChainAssignment ℓ x z a := by
      funext v
      cases v with
      | inl i =>
        let j := uvChainInteriorEquiv ℓ root i
        have hb : b j.1 = e a j :=
          congrFun (congrArg Prod.snd (split.apply_symm_apply (ζ,e a))) j
        have he : e a j = a i.1 i.2 := by
          change MeasurableEquiv.piCongrLeft (fun _ ↦ T) (uvChainInteriorEquiv ℓ root) (uvChainFlatten ℓ a) j = _
          rw [MeasurableEquiv.piCongrLeft_apply_apply]
          rfl
        simpa only [rt,uvAnchoredAssign,dif_neg (by simp : (Sum.inl i : A) ≠ Sum.inr root),
          uvChainAssignment] using hb.trans he
      | inr e' =>
        by_cases h : e' = root
        · subst e'
          simp [rt,uvAnchoredAssign,uvChainAssignment,hRoot]
        · have hv : (Sum.inr e' : A) ≠ rt := fun he ↦ h (Sum.inr.inj he)
          let j : Subtype ext := ⟨⟨Sum.inr e',hv⟩,rfl⟩
          have hb : b j.1 = ζ j := congrFun (congrArg Prod.fst (split.apply_symm_apply (ζ,e a))) j
          simpa only [uvAnchoredAssign,dif_neg hv,uvChainAssignment] using hb
    change uvAritySectorDiagramAmplitude4 u m δ x z φ ℓ p a = F (e a)
    rw [uvAritySectorDiagramAmplitude4_graph u m δ x z φ ℓ p hp a]
    change _ = uvAritySectorAnchoredDiagram4 u m δ φ p root b
    change uvAnchoredAssign (Sum.inr root : UVChainVertex ℓ) 0 b = _ at hAssign
    simp only [uvAritySectorAnchoredDiagram4,hAssign]

end PAM4D
