import PAM4D.UVSectorAnchoredProfile
import PAM4D.UVSectorDiagramBound
import PAM4D.UVArityOrderedAnchored
import PAM4D.EndpointAnchoredNorm

/-!
# Complete weighted ultraviolet bounds for the actual ordered diagrams
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal NNReal

noncomputable section
namespace PAM4D

variable {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)]

private theorem uvSectorExteriorWeight_le_full [DecidableEq V] (P : ℕ) {n : ℕ} (root : V)
    (v : Fin n → UVDiagramFreeVertex root) (a : UVDiagramFreeVertex root → PAMTorus L) :
    uvExteriorWeight P (fun j => a (v j)) ≤
      (1 + uvLabeledDiameter root (uvAnchoredAssign root 0 a)) ^ P := by
  let b : Fin (n+1) → PAMTorus L := Fin.cons 0 (fun j => a (v j))
  let f := uvAnchoredAssign root 0 a
  let i : Fin (n+1) → V := Fin.cons root (fun j => (v j).1)
  have hi (j : Fin (n+1)) : b j = f (i j) := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [b,f,i,uvAnchoredAssign]
    · simp [b,f,i,uvAnchoredAssign,(v j).2]
  have hD : uvVertexDiameter b ≤ uvLabeledDiameter root f := by
    unfold uvVertexDiameter
    apply Finset.sup'_le
    intro edge _
    rw [hi,hi]
    exact Finset.le_sup' (fun e : V × V ↦ dist (f e.1) (f e.2))
      (mem_univ (i edge.1,i edge.2))
  exact pow_le_pow_left₀ (by linarith [uvVertexDiameter_nonneg b]) (add_le_add_left hD 1) _

set_option maxHeartbeats 850000 in
theorem uvAritySectorDiagramIntegral4_weighted_le (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ≥0, ∀ {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V] {n : ℕ} {δ : ℝ},
      1 ≤ L → 0 < δ → δ ≤ 1 → ∀ (u m : V → ℂ),
      (∀ v, ‖u v‖ = 1) → (∀ v, κ ≤ (u v).re) → (∀ v, 0 ≤ (m v*u v).re) →
      ∀ (root : V × Bool) (ord : Fin n ≃ OtherEndpoint root)
      (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v+1) → Bool) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)),
      letI := uvInsertionOrder ℓ
      p ∈ diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w) →
      (∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root.1 v) →
      (∫⁻ ζ : Fin n → PAMTorus L, ENNReal.ofReal (uvExteriorWeight P ζ) *
        ‖∫ a, uvAritySectorDiagramAmplitude4 u m δ
          (fun v ↦ uvArityEndpointAt root ord ζ (v,false))
          (fun v ↦ uvArityEndpointAt root ord ζ (v,true)) φ ℓ p a‖ₑ) ≤
        ((B^(Fintype.card (UVChainInsertion ℓ)+Fintype.card V+p.length) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨B,hBound⟩ := uvSectorChainDiagramMass_bound P hκ hφ hc
  refine ⟨B,?_⟩
  intro L hL V hV n δ hL₁ hδ hδ₁ u m hu hku hm root ord ℓ w p hp hConn
  letI := uvInsertionOrder ℓ
  let T := PAMTorus L
  let r : UVChainVertex ℓ := Sum.inr root
  let ext := uvChainExteriorRest ℓ root
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UVDiagramFreeVertex r ↦ T) ext
  let o := ord.trans (uvChainExteriorRest_equiv ℓ root).symm
  let eo := MeasurableEquiv.piCongrLeft (fun _ : Subtype ext ↦ T) o
  let A := Subtype ext → T
  let Z := UVChainInterior ℓ root → T
  let W (ζ : A) := ENNReal.ofReal (uvExteriorWeight P (fun j ↦ ζ (o j)))
  let F (z : A × Z) := uvAritySectorAnchoredDiagram4 u m δ φ p root (e.symm z)
  let G (z : A) := W z * ‖∫ a : Z, F (z,a)‖ₑ
  have hW : Measurable W := ((uvExteriorWeight_continuous P L).measurable.comp
    (measurable_pi_lambda _ fun j ↦ measurable_pi_apply (o j))).ennreal_ofReal
  have hF : Measurable F := (uvAritySectorAnchoredDiagram4_measurable hL₁ u m hu
    (fun v ↦ hκ.trans_le (hku v)) δ hφ hc p root).comp e.symm.measurable
  have hE (ζ : Fin n → T) (v : Subtype ext) : eo ζ v = ζ (o.symm v) := by
    obtain ⟨j,rfl⟩ := o.surjective v
    rw [MeasurableEquiv.piCongrLeft_apply_apply,Equiv.symm_apply_apply]
  have hMPo : MeasurePreserving eo := volume_measurePreserving_piCongrLeft _ o
  have hMPr : MeasurePreserving e.symm :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ : UVDiagramFreeVertex r ↦ T) ext).symm
  have hInt := diagram_weighted_norm_sum_le (volume : Measure A) (volume : Measure Z)
    ({()} : Finset Unit) W hW (fun _ ↦ F) (fun _ _ ↦ hF)
  simp only [Finset.sum_singleton] at hInt
  let g (a : UVDiagramFreeVertex r → T) :=
    W (fun v ↦ a v.1) * ‖uvAritySectorAnchoredDiagram4 u m δ φ p root a‖ₑ
  have he (z : A × Z) (v : Subtype ext) : e.symm z v.1 = z.1 v :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply z)) v
  have hNodup := (diagramWickMatchingLists_nodup_endpoints hp).1
  calc
    _ = ∫⁻ ζ : Fin n → T, G (eo ζ) := by
      apply lintegral_congr
      intro ζ
      let f := uvArityEndpointAt root ord ζ
      let x (v : V) := f (v,false)
      let y (v : V) := f (v,true)
      have hxy (v : V × Bool) : uvChainEndpoints x y v = f v := by
        rcases v with ⟨v,b⟩
        cases b <;> rfl
      have hRoot : uvChainEndpoints x y root = 0 := by
        rw [hxy]
        simp [f,uvArityEndpointAt]
      change ENNReal.ofReal (uvExteriorWeight P ζ) *
        ‖∫ a, uvAritySectorDiagramAmplitude4 u m δ x y φ ℓ p a‖ₑ = _
      rw [uvAritySectorDiagramIntegral4_eq_anchored u m δ x y φ ℓ p hNodup root hRoot]
      have hζ (v : Subtype ext) : uvChainEndpoints x y (uvChainExteriorRest_equiv ℓ root v).1 = eo ζ v := by
        rw [hxy,hE]
        unfold f uvArityEndpointAt
        rw [dif_neg (uvChainExteriorRest_equiv ℓ root v).2]
        rfl
      have hww : W (eo ζ) = ENNReal.ofReal (uvExteriorWeight P ζ) := by
        simp only [W,hE,Equiv.symm_apply_apply]
      simp only [G,hww,F,hζ,e]
      rfl
    _ = ∫⁻ z : A, G z :=
      hMPo.lintegral_comp_emb eo.measurableEmbedding G
    _ ≤ ∫⁻ z : A × Z, g (e.symm z) := hInt.trans_eq (lintegral_congr fun z ↦ by
      simp only [g,F,he])
    _ = ∫⁻ a, g a := hMPr.lintegral_comp_emb e.symm.measurableEmbedding _
    _ ≤ uvFullExtendedDiagramMass volume (P:ℝ) r (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p)
      (uvChainEdgeKind ℓ) (uvSectorDiagramKernel4 L κ δ φ) 0 := by
      unfold uvFullExtendedDiagramMass
      rw [← volume_pi]
      apply lintegral_mono
      intro a
      let b := uvAnchoredAssign r 0 a
      let J (e : UVChainVertex ℓ × UVChainVertex ℓ) :=
        physicalUVDiagramKernel4 L (u (uvChainSlot ℓ e.1)) (m (uvChainSlot ℓ e.1)) δ φ
      let K := uvSectorDiagramKernel4 L κ δ φ
      have hEdge (e : UVChainVertex ℓ × UVChainVertex ℓ) (k : UVDiagramEdge) :
          ENNReal.ofReal ‖J e k (b e.1-b e.2)‖ ≤ K k (b e.1-b e.2) :=
        physicalUVDiagramKernel4_sector_majorization hκ (hu _) (hku _) (m _) (hm _) δ φ k _
      have hG : ‖uvAritySectorAnchoredDiagram4 u m δ φ p root a‖ₑ ≤
          (∏ e ∈ uvChainMandatoryEdges ℓ, K (uvChainEdgeKind ℓ e) (b e.1-b e.2)) *
          ∏ e ∈ uvChainCovarianceEdges ℓ p, K .covariance (b e.1-b e.2) := by
        change ‖(∏ e ∈ uvChainMandatoryEdges ℓ, J e (uvChainEdgeKind ℓ e) (b e.1-b e.2)) *
          (∏ e ∈ uvChainCovarianceEdges ℓ p, J e .covariance (b e.1-b e.2))‖ₑ ≤ _
        rw [← ofReal_norm_eq_enorm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),norm_prod,norm_prod,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _),
          ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _)]
        exact mul_le_mul' (Finset.prod_le_prod' fun e _ ↦ hEdge e _)
          (Finset.prod_le_prod' fun e _ ↦ hEdge e _)
      change W (fun v ↦ a v.1) * ‖uvAritySectorAnchoredDiagram4 u m δ φ p root a‖ₑ ≤
        ENNReal.ofReal ((1+uvLabeledDiameter r b)^(P:ℝ)) *
          ((∏ e ∈ uvChainMandatoryEdges ℓ, K (uvChainEdgeKind ℓ e) (b e.1-b e.2)) *
            ∏ e ∈ uvChainCovarianceEdges ℓ p, K .covariance (b e.1-b e.2))
      rw [Real.rpow_natCast]
      apply mul_le_mul' _ hG
      unfold W b
      exact ENNReal.ofReal_le_ofReal (uvSectorExteriorWeight_le_full P r (fun j ↦ (o j).1) a)
    _ ≤ _ := hBound hL₁ hδ hδ₁ ℓ r hp hConn 0

end PAM4D
