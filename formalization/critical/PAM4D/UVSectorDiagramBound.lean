import PAM4D.UVSectorMajorant
import PAM4D.UVExtendedDiagramBound

/-!
# Positive ultraviolet diagram bound uniform in independently rotated slots
-/

open Function MeasureTheory Finset
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def uvSectorDiagramKernel4 (L : ℝ) [Fact (0 < L)] (κ δ : ℝ)
    (φ : Coordinates 4 → ℝ) : UVDiagramEdge → PAMTorus L → ℝ≥0∞
  | .propagator => uvSectorPropagatorMajorant L κ
  | .heat => fun x ↦ ENNReal.ofReal ‖physicalUVDiagramKernel4 L 1 0 δ φ .heat x‖
  | .covariance => fun x ↦ ENNReal.ofReal ‖physicalUVDiagramKernel4 L 1 0 δ φ .covariance x‖

theorem physicalUVDiagramKernel4_sector_majorization {κ : ℝ} (hκ : 0 < κ)
    {u : ℂ} (hu : ‖u‖ = 1) (hku : κ ≤ u.re) (m : ℂ) (hm : 0 ≤ (m*u).re)
    (δ : ℝ) (φ : Coordinates 4 → ℝ) (k : UVDiagramEdge) (x : T) :
    ENNReal.ofReal ‖physicalUVDiagramKernel4 L u m δ φ k x‖ ≤ uvSectorDiagramKernel4 L κ δ φ k x := by
  cases k
  · rw [ofReal_norm_eq_enorm]
    exact angledHeatPath4_unit_enorm_le_sectorMajorant hκ hu hku m hm x
  · exact le_rfl
  · exact le_rfl

theorem uvSectorDiagramKernel4_properties (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ≥0, ∀ {L : ℝ} [Fact (0 < L)] {δ : ℝ}, 1 ≤ L → 0 < δ → δ ≤ 1 →
      let J := uvSectorDiagramKernel4 L κ δ φ
      (∀ k, Measurable (J k)) ∧ (∀ k x, J k (-x) = J k x) ∧
      (∀ k, (∫⁻ y, ENNReal.ofReal ((1+dist y 0)^(P:ℝ)) * J k y) ≤ (B : ℝ≥0∞)) ∧
      (∀ x, J .covariance x ≤ (B : ℝ≥0∞)) := by
  obtain ⟨Cg,hCg,hProp⟩ := uvSectorPropagatorMajorant_weighted P hκ
  obtain ⟨C,hC⟩ := physicalUVDiagramKernel4_bounds P (κ := 1) zero_lt_one hφ hc
  let D : ℝ≥0 := ⟨Cg,hCg⟩
  refine ⟨max D C,?_⟩
  intro L hL δ hL₁ hδ hδ₁ J
  have hOther := @hC L hL 1 0 δ hL₁ (by simp) (by norm_num) (by simp) hδ hδ₁
  have hM := physicalUVDiagramKernel4_measurable hL₁ (u := 1) (by simp) (by norm_num) 0 δ hφ hc
  have hE := physicalUVDiagramKernel4_neg hL₁ 1 0 δ hφ hc
  have hD₁ : (D : ℝ≥0∞) ≤ (↑(max D C) : ℝ≥0∞) := by exact_mod_cast le_max_left D C
  have hC₁ : (C : ℝ≥0∞) ≤ (↑(max D C) : ℝ≥0∞) := by exact_mod_cast le_max_right D C
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    cases k
    · exact uvSectorPropagatorMajorant_measurable κ
    · exact (hM .heat).norm.ennreal_ofReal
    · exact (hM .covariance).norm.ennreal_ofReal
  · intro k x
    cases k
    · exact uvSectorPropagatorMajorant_neg κ x
    · exact congrArg (fun z : ℂ ↦ ENNReal.ofReal ‖z‖) (hE .heat x)
    · exact congrArg (fun z : ℂ ↦ ENNReal.ofReal ‖z‖) (hE .covariance x)
  · intro k
    cases k
    · have hG := @hProp L hL
      calc
        _ ≤ ENNReal.ofReal Cg := hG
        _ = (D : ℝ≥0∞) := by
          change ENNReal.ofReal (D : ℝ) = _
          exact ENNReal.ofReal_coe_nnreal
        _ ≤ _ := hD₁
    · exact (hOther.1 .heat).trans hC₁
    · exact (hOther.1 .covariance).trans hC₁
  · intro x
    change ENNReal.ofReal ‖physicalUVDiagramKernel4 L 1 0 δ φ .covariance x‖ ≤ _
    calc
      _ ≤ ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_le_ofReal (hOther.2 x)
      _ = (C : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ _ := hC₁

theorem uvSectorChainDiagramMass_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ≥0, ∀ {L : ℝ} [Fact (0 < L)] {δ : ℝ}, 1 ≤ L → 0 < δ → δ ≤ 1 →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (ℓ : V → ℕ) [LinearOrder (UVChainInsertion ℓ)]
      (root : UVChainVertex ℓ) {s : Finset (UVChainInsertion ℓ)}
      {p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)}, p ∈ diagramWickMatchingLists s →
      (∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) (uvChainSlot ℓ root) v) →
      ∀ x : PAMTorus L, uvFullExtendedDiagramMass volume (P:ℝ) root (uvChainMandatoryEdges ℓ)
        (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ)
        (uvSectorDiagramKernel4 L κ δ φ) x ≤
      ((B^(Fintype.card (UVChainInsertion ℓ) + Fintype.card V + p.length) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨B,hB⟩ := uvSectorDiagramKernel4_properties P hκ hφ hc
  refine ⟨B,?_⟩
  intro L hL δ hL₁ hδ hδ₁ V hV dV ℓ oL root s p hp hConn x
  letI : (volume : Measure (PAMTorus L)).IsNegInvariant := by
    constructor
    rw [volume_pi]
    exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq
  obtain ⟨hJM,hJE,hMass,hSup⟩ := hB hL₁ hδ hδ₁
  have hConn' : ∀ v, UVReach ((uvChainCovarianceEdges ℓ p).image (uvSlotEdge (uvChainSlot ℓ)))
      (uvChainSlot ℓ root) v := by
    simpa only [uvChainCovarianceEdges_projected] using hConn
  have h := uvFullExtendedDiagramMass_le volume (Nat.cast_nonneg P) (uvChainSlot ℓ) root
    (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ)
    (uvSectorDiagramKernel4 L κ δ φ) hJE hJM B (fun a b ↦ by simp only [dist_eq_norm,sub_zero]) hMass hSup
    (fun _ h ↦ uvChainMandatory_same_slot ℓ h) (uvChainMandatory_fiber_connected ℓ)
    (uvChainMandatory_card ℓ) hConn' x
  simpa only [uvChainMandatory_card_insertions,uvChainCovarianceEdges_card_of_matching ℓ hp] using h

end PAM4D
