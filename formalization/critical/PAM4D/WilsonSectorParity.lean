import PAM4D.WilsonCutoffParity
import PAM4D.WilsonSectorCovarianceDuhamel

/-!
# Simultaneous spatial inversion of independent-ray Wilson endpoint paths
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
local notation "T" => PAMTorus L

private theorem sectorChainNeg_measurePreserving (ℓ : V → ℕ) :
    MeasurePreserving (MeasurableEquiv.neg ((v : V) → Fin (ℓ v + 1) → T)) := by
  have h : MeasurePreserving (fun x : T ↦ -x) volume volume := by
    rw [volume_pi]
    exact measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))
  exact volume_preserving_pi (fun _ ↦ volume_preserving_pi (fun _ ↦ h))

theorem wilsonSectorCutoffConnectedPhysicalWord4_even (hL : 1 ≤ L)
    (u m : V → ℂ) (δ cut : ℝ) (x z : V → T) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) :
    wilsonSectorCutoffConnectedPhysicalWord4 u m δ cut (-x) (-z) φ root ℓ w ord =
      wilsonSectorCutoffConnectedPhysicalWord4 u m δ cut x z φ root ℓ w ord := by
  unfold wilsonSectorCutoffConnectedPhysicalWord4
  rw [← (sectorChainNeg_measurePreserving (L := L) ℓ).integral_comp']
  apply integral_congr_ae
  refine .of_forall fun q ↦ ?_
  have hCov (d : T) : physicalUVCovariance4 L φ (-d) = physicalUVCovariance4 L φ d :=
    periodizedMollifierCorrelation_neg hL (Complex.continuous_ofReal.comp hφ)
      (hcφ.comp_left Complex.ofReal_zero) d
  change ((∏ v, wilsonChainHeatAmplitude4 L (u v) (m v) δ cut (-x v) (-z v) (ℓ v) (-(q v))) *
    ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p ↦ ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
      (p.map (fun e ↦ physicalUVCovariance4 L φ (-(q e.1.1 e.1.2) - -(q e.2.1 e.2.2)))).prod) = _
  have h (x y : T) : -x - -y = -(x - y) := by abel
  simp only [wilsonChainHeatAmplitude4_even, h, hCov]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

set_option maxHeartbeats 600000 in
theorem wilsonSectorCutoffWhiteEndpointCumulant_even (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V) (z : V × Bool → T) :
    wilsonSectorCutoffWhiteEndpointCumulant (P := P) u m hu huRe hδ cut G Q M r A (-z) =
      wilsonSectorCutoffWhiteEndpointCumulant (P := P) u m hu huRe hδ cut G Q M r A z := by
  have hExpand (y : V × Bool → T) :=
    wilsonSectorCutoffSmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA u m hu huRe hδ cut
      (fun v ↦ y (v, false)) (fun v ↦ y (v, true)) (fun v ↦ uvArityRightHeatProfile4 hδ (y (v, true)))
      (fun _ _ ↦ rfl) hG hQ M r root
  unfold wilsonSectorCutoffWhiteEndpointCumulant
  rw [hExpand (-z), hExpand z]
  apply Finset.sum_congr rfl
  intro f _
  change _ * wilsonSectorCutoffConnectedPhysicalWord4 u m δ cut
    (-(fun v ↦ z (v, false))) (-(fun v ↦ z (v, true))) φ root _ _ _ = _
  rw [wilsonSectorCutoffConnectedPhysicalWord4_even hL u m δ cut _ _ hφ hc]

local notation "Z" => (V × Bool → T)

set_option maxHeartbeats 600000 in
/-- The two spatial symmetries of the actual phase-space densities also
hold for the endpoint tangent before the Wilson clock is introduced. -/
theorem wilsonSectorStochasticEndpointTangent_stationary_even (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t)
    (root : V) :
    let D (z : Z) := wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n hτ A (t, z)
    (∀ a z, D (fun j ↦ a + z j) = D z) ∧ (∀ z, D (-z) = D z) := by
  intro D
  let F := wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n hτ A
  obtain ⟨_, _, hD⟩ :=
    wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn hτ A hAM hMom
  have hPath (x y : Z) (h : ∀ s, F (s, x) = F (s, y)) : D x = D y := by
    have hX := hD t ht x
    have hY := hD t ht y
    have hEq : (fun s ↦ F (s, x)) = (fun s ↦ F (s, y)) := funext h
    change HasDerivAt (fun s ↦ F (s, x)) (D x) t at hX
    rw [hEq] at hX
    exact hX.unique hY
  constructor
  · intro a z
    apply hPath
    intro s
    simp only [F, wilsonSectorStochasticEndpointPath_eq_white]
    exact wilsonSectorCutoffWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA u m hu huRe
      hτ s hG hQ M n root a z
  · intro z
    apply hPath
    intro s
    simp only [F, wilsonSectorStochasticEndpointPath_eq_white]
    exact wilsonSectorCutoffWhiteEndpointCumulant_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA u m hu huRe
      hτ s hG hQ M n root z

end PAM4D
