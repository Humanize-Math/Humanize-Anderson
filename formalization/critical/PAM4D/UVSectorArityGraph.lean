import PAM4D.UVArityAnchored

/-!
# Exact ultraviolet graph products when slots have different angles and masses
-/

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def uvAritySectorDiagramAmplitude4 (u m : V → ℂ) (δ : ℝ) (x z : V → T)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (a : ∀ v, Fin (ℓ v+1) → T) : ℂ :=
  (∏ v, uvPhysicalChainHeatAmplitude4 L (u v) (m v) δ (x v) (z v) (ℓ v) (a v)) *
    (p.map (fun e ↦ physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod

theorem uvAritySectorDiagramAmplitude4_const (u : ℂ) (m : V → ℂ) (δ : ℝ) (x z : V → T)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    uvAritySectorDiagramAmplitude4 (fun _ ↦ u) m δ x z φ ℓ p =
      uvArityDiagramAmplitude4 u m δ x z φ ℓ p := rfl

omit [Fintype V] in
private theorem uvSectorPropagator_injective (ℓ : V → ℕ) :
    Function.Injective (uvChainPropagatorEdge ℓ) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have h' := Sum.inl.inj (congrArg Prod.fst h)
  have he := congrArg Sigma.fst h'
  dsimp only [uvChainPropagatorEdge] at h' he
  subst j
  have hab : a.castSucc = b.castSucc := by
    simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using h'
  have hab' : a = b := Fin.ext (congrArg (fun z : Fin (ℓ i+1) ↦ z.val) hab)
  rw [hab']

omit [Fintype V] in
private theorem uvSectorHeat_injective (ℓ : V → ℕ) :
    Function.Injective (uvChainHeatEdge ℓ) :=
  fun _ _ h ↦ Sum.inr.inj (congrArg Prod.fst h)

private theorem uvSectorMandatory_disjoint (ℓ : V → ℕ) :
    Disjoint (uvChainPropagatorEdges ℓ) (uvChainHeatEdges ℓ) := by
  apply disjoint_left.mpr
  intro e h₁ h₂
  obtain ⟨a, _, rfl⟩ := mem_image.mp h₁
  obtain ⟨b, _, hab⟩ := mem_image.mp h₂
  cases congrArg Prod.fst hab

set_option maxHeartbeats 600000 in
theorem uvAritySectorDiagramAmplitude4_graph (u m : V → ℂ) (δ : ℝ) (x z : V → T)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (hp : p.Nodup) (a : ∀ v, Fin (ℓ v+1) → T) :
    let b := uvChainAssignment ℓ x z a
    let J (e : UVChainVertex ℓ × UVChainVertex ℓ) :=
      physicalUVDiagramKernel4 L (u (uvChainSlot ℓ e.1)) (m (uvChainSlot ℓ e.1)) δ φ
    uvAritySectorDiagramAmplitude4 u m δ x z φ ℓ p a =
      (∏ e ∈ uvChainMandatoryEdges ℓ, J e (uvChainEdgeKind ℓ e) (b e.1-b e.2)) *
        ∏ e ∈ uvChainCovarianceEdges ℓ p, J e .covariance (b e.1-b e.2) := by
  let b := uvChainAssignment ℓ x z a
  let J (e : UVChainVertex ℓ × UVChainVertex ℓ) :=
    physicalUVDiagramKernel4 L (u (uvChainSlot ℓ e.1)) (m (uvChainSlot ℓ e.1)) δ φ
  let covEdge (e : UVChainInsertion ℓ × UVChainInsertion ℓ) : UVChainVertex ℓ × UVChainVertex ℓ :=
    (Sum.inl e.1, Sum.inl e.2)
  have hInj : Function.Injective covEdge := fun e f h ↦
    Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))
  have hCov :
      (∏ e ∈ uvChainCovarianceEdges ℓ p, J e .covariance (b e.1-b e.2)) =
        (p.map (fun e ↦ physicalUVCovariance4 L φ (a e.1.1 e.1.2-a e.2.1 e.2.2))).prod := by
    change (p.map covEdge).toFinset.prod _ = _
    rw [List.prod_toFinset _ (hp.map hInj),List.map_map]
    rfl
  have hMandatory :
      (∏ e ∈ uvChainMandatoryEdges ℓ, J e (uvChainEdgeKind ℓ e) (b e.1-b e.2)) =
        ∏ v, uvPhysicalChainHeatAmplitude4 L (u v) (m v) δ (x v) (z v) (ℓ v) (a v) := by
    rw [uvChainMandatoryEdges,prod_union (uvSectorMandatory_disjoint ℓ),uvChainPropagatorEdges,uvChainHeatEdges,
      prod_image (fun _ _ _ _ h ↦ uvSectorPropagator_injective ℓ h),
      prod_image (fun _ _ _ _ h ↦ uvSectorHeat_injective ℓ h),
      Fintype.prod_sigma,Fintype.prod_prod_type,← prod_mul_distrib]
    apply prod_congr rfl
    intro v hv
    rw [Fintype.prod_bool]
    simp only [J,b,uvChainPropagatorEdge,uvChainHeatEdge,uvChainBoundaryInsertion,uvChainAssignment,
      uvChainEndpoints,uvChainEdgeKind,uvChainSlot,physicalUVDiagramKernel4,uvPhysicalChainHeatAmplitude4,
      if_true,Bool.false_eq_true,if_false]
    ring
  change _ = _ * _
  rw [hMandatory,hCov]
  rfl

end PAM4D
