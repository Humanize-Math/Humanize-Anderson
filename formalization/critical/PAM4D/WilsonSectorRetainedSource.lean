import PAM4D.WilsonSectorSourceSum
import PAM4D.WilsonRetainedSourceAggregation

/-!
# The physical retained source is bounded by the arity polynomial
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1300000 in
theorem wilsonSectorLogEndpointSource_retained_arity_bound (p : ℕ) {ρ γ δ c a₀ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀) (hSmall : 2 * δ * (Real.exp (2 * γ/a₀)) ^ 2 ≤ c / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huSector : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε t : ℝ} (hε : 0 < ε) (ht : t < wilsonSectorFullEnd ε ρ γ a₀)
      (hCorner : t ≠ wilsonShortEnd ε ρ) (root : V),
      let r := wilsonLogRadius ε t
      let s := wilsonSectorHeatTime ε ρ γ a₀ t
      let k := Fintype.card V
      let hτ : 0 < δ * r ^ 2 := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε t) 2)
      let X (i : V) (j : ℕ) (a b : PAMTorus L) (ω : Ω) :=
        wilsonSmoothedVertexEndpoint (hu i) (hc.trans_le (huSector i)) (m i) (G i) (Q i) M j hτ s (A ω) a b
      let D (n : V → Fin (M + 1)) := wilsonSectorLogEndpointSource (Ω := Ω) (V := V) (L := L) (P := P)
        u m hu (fun i ↦ hc.trans_le (huSector i)) hε hδ ρ γ a₀ G Q
        (fun _ ↦ M) (fun v ↦ (n v : ℕ)) A t
      ∀ Y : ℕ → ℝ≥0∞,
      (∀ {I : Type} [Fintype I] (_root : I) (d : I → V),
        (∑ n ∈ wilsonRetainedSlotDegrees I M,
          wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (n v : ℕ))) ≤ Y (Fintype.card I)) →
      (∑ n ∈ wilsonRetainedSlotDegrees V M, aritySpatialScale r k * endpointAnchoredNorm r p (D n)) ≤
        ENNReal.ofReal C * (k : ℝ≥0∞) *
          (Y (k + 1) + ∑ a ∈ range k, ((k - 1).choose a : ℝ≥0∞) * (Y (a + 1) * Y (k - a))) := by
  obtain ⟨C, hC, hBound⟩ := wilsonSectorLogEndpointSource_norm_split (P := P) p hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  refine ⟨C, hC, ?_⟩
  intro V _ L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm G Q hG hQ M ε t
    hε ht hCorner root r s k hτ X D Y hCap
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
      (aritySpatialScale r (k + 1) * endpointAnchoredNorm r p
        (wilsonUpwardEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.1 j.1.2) +
        ∑ B : WilsonEndpointSplit i,
          (aritySpatialScale r (B.1.card + 1) * endpointAnchoredNorm r p
            (wilsonLeftEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.1 B.1)) *
          (aritySpatialScale r ((hierarchyRemaining i \ B.1).card + 1) * endpointAnchoredNorm r p
            (wilsonRightEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.2 (hierarchyRemaining i \ B.1))))
  have hPoint (n : V → Fin (M + 1)) :
      aritySpatialScale r k * endpointAnchoredNorm r p (D n) ≤ ENNReal.ofReal C * F n :=
    hBound hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm hG hQ (fun _ ↦ M)
      (fun v ↦ (n v : ℕ)) (fun v ↦ Nat.lt_succ_iff.mp (n v).isLt) hε ht hCorner root
  change (∑ n ∈ S, aritySpatialScale r k * endpointAnchoredNorm r p (D n)) ≤ _
  refine (Finset.sum_le_sum (fun n _ ↦ hPoint n)).trans ?_
  rw [← Finset.mul_sum, mul_assoc (ENNReal.ofReal C)]
  apply mul_le_mul_left'
  exact (wilsonRetainedDaughterNorms_le (P := P) r p M X Y hReg hCap).trans_eq
    (wilsonNormalizedSource_arityPolynomial (V := V) Y)

end PAM4D
