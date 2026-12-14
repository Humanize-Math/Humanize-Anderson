import PAM4D.UVArityDiagramSum
import PAM4D.SignedPhysicalDiagram

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

noncomputable section

namespace PAM4D

section HaarCoordinates

variable {V : Type} [Fintype V] {T : Type*} [MeasureSpace T]

/-- Flatten a dependent array of insertion coordinates without changing their order. -/
def uvChainFlatten (ℓ : V → ℕ) :
    ((v : V) → Fin (ℓ v + 1) → T) ≃ᵐ (UVChainInsertion ℓ → T) where
  toFun := fun a j => a j.1 j.2
  invFun := fun a v j => a ⟨v,j⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := measurable_pi_lambda _ fun j =>
    (measurable_pi_apply j.2).comp (measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_lambda _ fun v =>
    measurable_pi_lambda _ fun j => measurable_pi_apply (⟨v,j⟩ : UVChainInsertion ℓ)

theorem uvChainFlatten_volume_preserving [SigmaFinite (volume : Measure T)] (ℓ : V → ℕ) :
    MeasurePreserving (uvChainFlatten (T := T) ℓ) := by
  refine ⟨(uvChainFlatten ℓ).measurable, ?_⟩
  let e := uvChainFlatten (T := T) ℓ
  rw [volume_pi]
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  have hPre : e ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun v => Set.pi Set.univ (fun j => s ⟨v,j⟩)) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, e, uvChainFlatten,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    exact ⟨fun h v j => h ⟨v,j⟩, fun h j => h j.1 j.2⟩
  change (volume.map e) (Set.pi Set.univ s) = _
  rw [e.map_apply, hPre, volume_pi_pi]
  simp_rw [volume_pi_pi]
  rw [Fintype.prod_sigma]

end HaarCoordinates

section GraphCoordinates

variable {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)]

abbrev UVChainInterior (ℓ : V → ℕ) (root : V × Bool) :=
  {v : UVDiagramFreeVertex (Sum.inr root : UVChainVertex ℓ) // ¬uvChainExteriorRest ℓ root v}

/-- Insertions coincide with the interior vertices of an anchored chain diagram. -/
def uvChainInteriorEquiv (ℓ : V → ℕ) (root : V × Bool) :
    UVChainInsertion ℓ ≃ UVChainInterior ℓ root where
  toFun := fun i => ⟨⟨Sum.inl i, by simp⟩, by simp [uvChainExteriorRest]⟩
  invFun := by
    rintro ⟨⟨i | e, hi⟩, h⟩
    · exact i
    · exact False.elim (h rfl)
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨i | e, hi⟩, h⟩
    · rfl
    · exact False.elim (h rfl)

/-- Haar reindexing used when replacing a chain integral by its anchored graph. -/
def uvChainAnchoredInteriorCoordinates (ℓ : V → ℕ) (root : V × Bool) :
    ((v : V) → Fin (ℓ v + 1) → PAMTorus L) ≃ᵐ (UVChainInterior ℓ root → PAMTorus L) :=
  (uvChainFlatten ℓ).trans (MeasurableEquiv.piCongrLeft (fun _ => PAMTorus L) (uvChainInteriorEquiv ℓ root))

theorem uvChainAnchoredInteriorCoordinates_volume_preserving (ℓ : V → ℕ) (root : V × Bool) :
    MeasurePreserving (uvChainAnchoredInteriorCoordinates (L := L) ℓ root) :=
  (volume_measurePreserving_piCongrLeft (fun _ => PAMTorus L) (uvChainInteriorEquiv ℓ root)).comp
    (uvChainFlatten_volume_preserving ℓ)

/-- Exterior values put the left endpoint at false and the right endpoint at true. -/
def uvChainEndpoints (x z : V → PAMTorus L) (e : V × Bool) : PAMTorus L :=
  if e.2 then z e.1 else x e.1

/-- The full vertex assignment determined by the ordered chain coordinates. -/
def uvChainAssignment (ℓ : V → ℕ) (x z : V → PAMTorus L)
    (a : ∀ v, Fin (ℓ v + 1) → PAMTorus L) : UVChainVertex ℓ → PAMTorus L
  | .inl i => a i.1 i.2
  | .inr e => uvChainEndpoints x z e

omit [Fintype V] in
private theorem uvArityPropagator_injective (ℓ : V → ℕ) :
    Function.Injective (uvChainPropagatorEdge ℓ) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have h' := Sum.inl.inj (congrArg Prod.fst h)
  have he := congrArg Sigma.fst h'
  dsimp only [uvChainPropagatorEdge] at h' he
  subst j
  have hab : a.castSucc = b.castSucc := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h'
  have hab' : a = b := Fin.ext (congrArg (fun z : Fin (ℓ i + 1) => z.val) hab)
  rw [hab']

omit [Fintype V] in
private theorem uvArityHeat_injective (ℓ : V → ℕ) :
    Function.Injective (uvChainHeatEdge ℓ) :=
  fun _ _ h => Sum.inr.inj (congrArg Prod.fst h)

private theorem uvArityMandatory_disjoint (ℓ : V → ℕ) :
    Disjoint (uvChainPropagatorEdges ℓ) (uvChainHeatEdges ℓ) := by
  apply disjoint_left.mpr
  intro e h₁ h₂
  obtain ⟨a, _, rfl⟩ := mem_image.mp h₁
  obtain ⟨b, _, hab⟩ := mem_image.mp h₂
  cases congrArg Prod.fst hab

/-- An individual physical Wick diagram is exactly the product over the
    graph's mandatory edges and the Wick covariance edges. -/
theorem uvArityDiagramAmplitude4_graph (u m : ℂ) (δ : ℝ) (x z : V → PAMTorus L)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (hp : p.Nodup) (a : ∀ v, Fin (ℓ v + 1) → PAMTorus L) :
    let b := uvChainAssignment ℓ x z a
    let J := physicalUVDiagramKernel4 L u m δ φ
    uvArityDiagramAmplitude4 u (fun _ => m) δ x z φ ℓ p a =
      (∏ e ∈ uvChainMandatoryEdges ℓ, J (uvChainEdgeKind ℓ e) (b e.1 - b e.2)) *
        ∏ e ∈ uvChainCovarianceEdges ℓ p, J .covariance (b e.1 - b e.2) := by
  let b := uvChainAssignment ℓ x z a
  let J := physicalUVDiagramKernel4 L u m δ φ
  let covEdge (e : UVChainInsertion ℓ × UVChainInsertion ℓ) : UVChainVertex ℓ × UVChainVertex ℓ :=
    (Sum.inl e.1, Sum.inl e.2)
  have hInj : Function.Injective covEdge := fun e f h =>
    Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))
  have hCov :
      (∏ e ∈ uvChainCovarianceEdges ℓ p, J .covariance (b e.1 - b e.2)) =
        (p.map (fun e => physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod := by
    change (p.map covEdge).toFinset.prod _ = _
    rw [List.prod_toFinset _ (hp.map hInj), List.map_map]
    rfl
  have hMandatory :
      (∏ e ∈ uvChainMandatoryEdges ℓ, J (uvChainEdgeKind ℓ e) (b e.1 - b e.2)) =
        ∏ v, uvPhysicalChainHeatAmplitude4 L u m δ (x v) (z v) (ℓ v) (a v) := by
    rw [uvChainMandatoryEdges, prod_union (uvArityMandatory_disjoint ℓ), uvChainPropagatorEdges, uvChainHeatEdges,
      prod_image (fun _ _ _ _ h => uvArityPropagator_injective ℓ h),
      prod_image (fun _ _ _ _ h => uvArityHeat_injective ℓ h),
      Fintype.prod_sigma, Fintype.prod_prod_type, ← prod_mul_distrib]
    apply prod_congr rfl
    intro v hv
    rw [Fintype.prod_bool]
    simp only [J, b, uvChainPropagatorEdge, uvChainHeatEdge, uvChainBoundaryInsertion, uvChainAssignment,
      uvChainEndpoints, uvChainEdgeKind, physicalUVDiagramKernel4, uvPhysicalChainHeatAmplitude4,
      if_true, Bool.false_eq_true, if_false]
    ring
  change _ = _ * _
  rw [hMandatory, hCov]
  rfl

/-- Anchor the chain integral after applying a multiplicative function to
its spatial amplitude. The norm majorant is one such function. -/
theorem uvArityDiagramIntegral4_eq_anchored_map (f : ℂ →* ℂ) (u m : ℂ) (δ : ℝ) (x z : V → PAMTorus L)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (hp : p.Nodup) (root : V × Bool) (hRoot : uvChainEndpoints x z root = 0) :
    (∫ a, f (uvArityDiagramAmplitude4 u (fun _ => m) δ x z φ ℓ p a)) =
      uvAnchoredDiagramProfile (Sum.inr root) (uvChainExteriorRest ℓ root)
        (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ)
        (fun e d => f (physicalUVDiagramKernel4 L u m δ φ e d))
        (fun v => uvChainEndpoints x z (uvChainExteriorRest_equiv ℓ root v).1) := by
  let T := PAMTorus L
  let A := UVChainVertex ℓ
  let rt : A := Sum.inr root
  let ext := uvChainExteriorRest ℓ root
  let e := uvChainAnchoredInteriorCoordinates (L := L) ℓ root
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UVDiagramFreeVertex rt => T) ext
  let ζ (v : Subtype ext) := uvChainEndpoints x z (uvChainExteriorRest_equiv ℓ root v).1
  let F (a : UVChainInterior ℓ root → T) := uvAnchoredDiagramAmplitude rt
    (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ)
      (fun e d => f (physicalUVDiagramKernel4 L u m δ φ e d)) (split.symm (ζ,a))
  change _ = ∫ a, F a
  rw [← (uvChainAnchoredInteriorCoordinates_volume_preserving (L := L) ℓ root).integral_comp' F]
  apply integral_congr_ae
  exact .of_forall fun a => by
    let b := split.symm (ζ, e a)
    have hAssign : uvAnchoredAssign rt 0 b = uvChainAssignment ℓ x z a := by
      funext v
      cases v with
      | inl i =>
        let j := uvChainInteriorEquiv ℓ root i
        have hb : b j.1 = e a j :=
          congrFun (congrArg Prod.snd (split.apply_symm_apply (ζ, e a))) j
        have he : e a j = a i.1 i.2 := by
          change MeasurableEquiv.piCongrLeft (fun _ => T) (uvChainInteriorEquiv ℓ root) (uvChainFlatten ℓ a) j = _
          rw [MeasurableEquiv.piCongrLeft_apply_apply]
          rfl
        simpa only [rt, uvAnchoredAssign, dif_neg (by simp : (Sum.inl i : A) ≠ Sum.inr root),
          uvChainAssignment] using hb.trans he
      | inr e' =>
        by_cases h : e' = root
        · subst e'
          simp [rt, uvAnchoredAssign, uvChainAssignment, hRoot]
        · have hv : (Sum.inr e' : A) ≠ rt := fun he => h (Sum.inr.inj he)
          let j : Subtype ext := ⟨⟨Sum.inr e', hv⟩, rfl⟩
          have hb : b j.1 = ζ j := congrFun (congrArg Prod.fst (split.apply_symm_apply (ζ, e a))) j
          simpa only [uvAnchoredAssign, dif_neg hv, uvChainAssignment] using hb
    change f (uvArityDiagramAmplitude4 u (fun _ => m) δ x z φ ℓ p a) = F (e a)
    rw [uvArityDiagramAmplitude4_graph u m δ x z φ ℓ p hp a]
    change _ = uvAnchoredDiagramAmplitude rt (uvChainMandatoryEdges ℓ)
      (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ) (fun e d => f (physicalUVDiagramKernel4 L u m δ φ e d)) b
    simp only [uvAnchoredDiagramAmplitude, hAssign, map_mul, map_prod]
    congr 1

/-- A fixed word pairing with the left/right endpoints supplied explicitly
    matches the signed anchored graph profile pointwise. -/
theorem uvArityDiagramIntegral4_eq_anchored (u m : ℂ) (δ : ℝ) (x z : V → PAMTorus L)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (hp : p.Nodup) (root : V × Bool) (hRoot : uvChainEndpoints x z root = 0) :
    (∫ a, uvArityDiagramAmplitude4 u (fun _ => m) δ x z φ ℓ p a) =
      uvAnchoredDiagramProfile (Sum.inr root) (uvChainExteriorRest ℓ root)
        (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ)
        (physicalUVDiagramKernel4 L u m δ φ)
        (fun v => uvChainEndpoints x z (uvChainExteriorRest_equiv ℓ root v).1) :=
  uvArityDiagramIntegral4_eq_anchored_map (MonoidHom.id ℂ) u m δ x z φ ℓ p hp root hRoot

end GraphCoordinates

end PAM4D
