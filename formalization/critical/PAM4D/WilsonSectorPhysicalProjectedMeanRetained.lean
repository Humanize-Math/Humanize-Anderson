import PAM4D.WilsonProjectedDaughterAggregation
import PAM4D.WilsonSectorPhysicalProjectedMeanSource

/-!
# The mixed-sector projected mean source is bounded by y₂+x₁²
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local instance (priority := 2000) sectorProjectedRetainedDecEq : DecidableEq (Fin 1) := Classical.decEq _

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogEndpointSource_projected_mean_retained_bound (p : ℕ) {ρ γ δ c a₀ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀) (hSmall : 2 * δ * (Real.exp (2 * γ/a₀)) ^ 2 ≤ c / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : Fin 1 → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huSector : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      {G Q : Fin 1 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε t : ℝ} (hε : 0 < ε) (ht : t < wilsonSectorFullEnd ε ρ γ a₀)
      (hCorner : t ≠ wilsonShortEnd ε ρ) (root : Fin 1),
      let r := wilsonLogRadius ε t
      let s := wilsonSectorHeatTime ε ρ γ a₀ t
      let hτ : 0 < δ * r ^ 2 := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε t) 2)
      let X (i : Fin 1) (j : ℕ) (a b : PAMTorus L) (ω : Ω) :=
        wilsonSmoothedVertexEndpoint (hu i) (hc.trans_le (huSector i)) (m i) (G i) (Q i) M j hτ s (A ω) a b
      let D (n : Fin 1 → Fin (M + 1)) := wilsonSectorLogEndpointSource (Ω := Ω) (L := L) (P := P) u m hu (fun i ↦ hc.trans_le (huSector i))
        hε hδ ρ γ a₀ G Q (fun _ ↦ M) (fun v ↦ (n v : ℕ)) A t
      ∀ X₁ Y₂ : ℝ≥0∞,
      (∀ {I : Type} [Fintype I] (_root : I) (d : I → Fin 1), Fintype.card I = 1 →
        (∑ n ∈ wilsonRetainedSlotDegrees I M,
          wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (n v : ℕ))) ≤ X₁) →
      (∀ d : Fin 2 → Fin 1, (∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M,
        wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 2 (by decide)) r p (δ * r ^ 2)
          (wilsonSlotEndpointFamily (P := P) X d (fun v ↦ (n v : ℕ)))) ≤ Y₂) →
      (∑ n ∈ wilsonRetainedSlotDegrees (Fin 1) M, aritySpatialScale r 1 *
        wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 1 (by decide)) r p (δ * r ^ 2) (D n)) ≤
        ENNReal.ofReal C * (Y₂ + X₁ * X₁) := by
  obtain ⟨C, hC, hBound⟩ := wilsonSectorLogEndpointSource_norm_split_projected_mean (P := P) p hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  refine ⟨C, hC, ?_⟩
  intro L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm G Q hG hQ M ε t
    hε ht hCorner root r s hτ X D X₁ Y₂ hCap hProj
  let V := Fin 1
  let T := PAMTorus L
  have hReg {I : Type} [Fintype I] (root : I) (d : I → V) (n : I → ℕ) :
      let F := wilsonSlotEndpointFamily (P := P) X d n
      Measurable F ∧ ∀ a z, F (fun j ↦ a + z j) = F z := by
    let e : I × Bool → I × Bool := id
    obtain ⟨hM, _, hS⟩ := wilsonSectorEndpointFamily_actual_regular root d e hL W hφ hcφ hφM hB ξ hξ hVersion
      A hA u m hu (fun i ↦ hc.trans_le (huSector i)) hτ s hG hQ (fun _ ↦ M) n
    exact ⟨hM,hS⟩
  let S := wilsonRetainedSlotDegrees V M
  let F (n : V → Fin (M + 1)) :=
    ∑ i, ∑ j : WilsonDegreeSplit (fun v ↦ (n v : ℕ)) i,
      (wilsonProjectedEndpointNorm (wilsonMeanUpwardOrder i) r p (δ * r ^ 2)
        (wilsonUpwardEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.1 j.1.2) +
        ∑ B : WilsonEndpointSplit i,
          (aritySpatialScale r (B.1.card + 1) * endpointAnchoredNorm r p
            (wilsonLeftEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.1 B.1)) *
          (aritySpatialScale r ((hierarchyRemaining i \ B.1).card + 1) * endpointAnchoredNorm r p
            (wilsonRightEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.2 (hierarchyRemaining i \ B.1))))
  have hPoint (n : V → Fin (M + 1)) :
      aritySpatialScale r 1 * wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 1 (by decide)) r p
        (δ * r ^ 2) (D n) ≤ ENNReal.ofReal C * F n :=
    hBound hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm hG hQ (fun _ ↦ M)
      (fun v ↦ (n v : ℕ)) (fun v ↦ Nat.lt_succ_iff.mp (n v).isLt) hε ht hCorner root
  change (∑ n ∈ S, aritySpatialScale r 1 * wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 1 (by decide))
    r p (δ * r ^ 2) (D n)) ≤ _
  refine (Finset.sum_le_sum (fun n _ ↦ hPoint n)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_left' (wilsonRetainedProjectedMeanDaughterNorms_le r (δ * r ^ 2) p M X X₁ Y₂ hReg hCap hProj) _

end PAM4D
