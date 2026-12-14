import PAM4D.WilsonCutoffEndpointStationarity

/-!
# Simultaneous inversion of the physical Wilson cumulant endpoints
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
local notation "T" => PAMTorus L

private theorem wilsonChainNeg_measurePreserving (ℓ : V → ℕ) :
    MeasurePreserving (MeasurableEquiv.neg ((v : V) → Fin (ℓ v + 1) → T)) := by
  have h : MeasurePreserving (fun x : T ↦ -x) volume volume := by
    rw [volume_pi]
    exact measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))
  exact volume_preserving_pi (fun _ ↦ volume_preserving_pi (fun _ ↦ h))

theorem wilsonChainHeatAmplitude4_even (u m : ℂ) (δ cut : ℝ) (x z : T) (n : ℕ)
    (q : Fin (n + 1) → T) :
    wilsonChainHeatAmplitude4 L u m δ cut (-x) (-z) n (-q) =
      wilsonChainHeatAmplitude4 L u m δ cut x z n q := by
  have h (x y : T) : -x - -y = -(x - y) := by abel
  simp only [wilsonChainHeatAmplitude4, Pi.neg_apply, h, compactTorusHeat4_neg, angledHeatPath4_neg]

theorem wilsonArityConnectedPhysicalWord4_even (hL : 1 ≤ L)
    (u : ℂ) (m : V → ℂ) (δ cut : ℝ) (x z : V → T) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) :
    wilsonArityConnectedPhysicalWord4 u m δ cut (-x) (-z) φ root ℓ w ord =
      wilsonArityConnectedPhysicalWord4 u m δ cut x z φ root ℓ w ord := by
  unfold wilsonArityConnectedPhysicalWord4
  rw [← (wilsonChainNeg_measurePreserving (L := L) ℓ).integral_comp']
  apply integral_congr_ae
  refine .of_forall fun q ↦ ?_
  have hCov (d : T) : physicalUVCovariance4 L φ (-d) = physicalUVCovariance4 L φ d :=
    periodizedMollifierCorrelation_neg hL (Complex.continuous_ofReal.comp hφ)
      (hcφ.comp_left Complex.ofReal_zero) d
  change ((∏ v, wilsonChainHeatAmplitude4 L u (m v) δ cut (-x v) (-z v) (ℓ v) (-(q v))) *
    ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p ↦ ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
      (p.map (fun e ↦ physicalUVCovariance4 L φ (-(q e.1.1 e.1.2) - -(q e.2.1 e.2.2)))).prod) = _
  have h (x y : T) : -x - -y = -(x - y) := by abel
  simp only [wilsonChainHeatAmplitude4_even, h, hCov]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

set_option maxHeartbeats 600000 in
theorem wilsonWhiteEndpointCumulant_even (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V) (z : V × Bool → T) :
    wilsonWhiteEndpointCumulant (P := P) hu huRe m hδ cut G Q M r A (-z) =
      wilsonWhiteEndpointCumulant (P := P) hu huRe m hδ cut G Q M r A z := by
  have hExpand (y : V × Bool → T) :=
    wilsonAritySmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA hu huRe m hδ cut
      (fun v ↦ y (v, false)) (fun v ↦ y (v, true)) (fun v ↦ uvArityRightHeatProfile4 hδ (y (v, true)))
      (fun _ _ ↦ rfl) hG hQ M r root
  unfold wilsonWhiteEndpointCumulant
  rw [hExpand (-z), hExpand z]
  apply Finset.sum_congr rfl
  intro f _
  change _ * wilsonArityConnectedPhysicalWord4 u m δ cut
    (-(fun v ↦ z (v, false))) (-(fun v ↦ z (v, true))) φ root _ _ _ = _
  rw [wilsonArityConnectedPhysicalWord4_even hL u m δ cut _ _ hφ hc]

end PAM4D
