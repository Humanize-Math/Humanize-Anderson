import PAM4D.UVAbsoluteSlotCoefficients
import PAM4D.WilsonCutoffDiagramSum
import PAM4D.WilsonPhysicalDuhamel
import PAM4D.WilsonFiniteArityNorm

/-!
# The actual retained cumulants vanish past the arity ceiling
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem wilsonConnectedMatching_min_degree (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    [LinearOrder (UVChainInsertion ℓ)] (root : V) {pairs : List (UVChainInsertion ℓ × UVChainInsertion ℓ)}
    (hp : pairs ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
      (fun p ↦ ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v)) :
    2 * (Fintype.card V - 1) ≤ ∑ v, ((uvGaussianPositions (w v)).card + 2 * uvBareVertexCount (ℓ v) (w v)) := by
  obtain ⟨hWick, hConn⟩ := Finset.mem_filter.mp hp
  obtain ⟨S, _, hS, hCount⟩ := uvConnected_spanningGrowth hConn
  have h₀ : (diagramWickProjectedEdges (V := V) Sigma.fst pairs).card ≤ pairs.length := by
    unfold diagramWickProjectedEdges
    exact (List.toFinset_card_le _).trans_eq (List.length_map _)
  have h₁ := Finset.card_le_card hS
  have hLen := diagramWickMatchingLists_length hWick
  rw [uvOrderedFamilyGaussianPositions_card4] at hLen
  rw [Finset.sum_add_distrib]
  omega

set_option maxHeartbeats 850000 in
theorem wilsonWhiteEndpointCumulant_zero_of_retained_arity (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {τ : ℝ} (hτ : 0 < τ) (cut : ℝ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M : ℕ) (n : V → Fin (M + 1)) (hn : n ∈ wilsonRetainedSlotDegrees V M)
    (hArity : M < 2 * (Fintype.card V - 1)) (root : V) (z : V × Bool → T) :
    wilsonWhiteEndpointCumulant (P := P) hu huRe m hτ cut G Q (fun _ ↦ M) (fun v ↦ (n v : ℕ)) A z = 0 := by
  let x (v : V) := z (v,false)
  let y (v : V) := z (v,true)
  let f (v : V) := uvArityRightHeatProfile4 hτ (y v)
  have h := wilsonAritySmoothedCoefficient_cumulant_connected hL W hφ hcφ hφM hB ξ hξ hVersion A hA
    hu huRe m hτ cut x y f (fun _ _ ↦ rfl) hG hQ (fun _ ↦ M) (fun v ↦ (n v : ℕ)) root
  unfold wilsonWhiteEndpointCumulant
  rw [h]
  apply Finset.sum_eq_zero
  intro a _
  let ℓ (v : V) := ((a v).1 : ℕ)
  let w (v : V) := (a v).2
  letI : LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder ℓ
  by_cases hCut : M < ∑ v, ((uvGaussianPositions (a v).2).card + 2 * uvBareVertexCount (a v).1 (a v).2)
  · rw [uvArityAbsoluteSlotCoefficient_zero_of_cutoff M G Q a n hn hCut, zero_mul]
  · have hEmpty : ((diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p ↦ ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v)) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro pairs hp
      have h := wilsonConnectedMatching_min_degree ℓ w root hp
      exact hCut (hArity.trans_le h)
    have hWord := wilsonArityConnectedPhysicalWord4_eq_sum_integrals hL hu huRe m hτ cut x y hφ hcφ root ℓ w (uvInsertionOrder ℓ)
    rw [hEmpty, Finset.sum_empty] at hWord
    rw [hWord, mul_zero]

set_option maxHeartbeats 850000 in
theorem wilsonFiniteArityNorm_zero_of_retained_arity (p M k : ℕ) (hArity : M < 2 * (k - 1)) (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {τ : ℝ} (hτ : 0 < τ) (cut r : ℝ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v)) :
    let X (i : V) (j : ℕ) (a b : T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) M j hτ cut (A ω) a b
    wilsonFiniteArityNorm (P := P) r p M X k = 0 := by
  intro X
  unfold wilsonFiniteArityNorm
  apply le_antisymm ?_ (zero_le _)
  apply iSup_le
  intro d
  have hr₀ : 0 < k := by omega
  let root : Fin k := ⟨0, hr₀⟩
  have hK : M < 2 * (Fintype.card (Fin k) - 1) := by simpa only [Fintype.card_fin] using hArity
  have hZero : (∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M,
      wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (n v : ℕ))) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hF : wilsonSlotEndpointFamily (P := P) X d (fun v ↦ (n v : ℕ)) = 0 := by
      funext z
      have h := wilsonWhiteEndpointCumulant_zero_of_retained_arity hL W hφ hcφ hφM hB ξ hξ hVersion A hA
        hu huRe (m ∘ d) hτ cut (fun v ↦ hG (d v)) (fun v ↦ hQ (d v)) M n hn hK root z
      unfold wilsonSlotEndpointFamily wilsonEndpointFamily X
      simp only [wilsonSmoothedVertexEndpoint_eq_arity]
      exact h
    simp [wilsonSlotEndpointNorm, hF, endpointAnchoredNorm, endpointAnchoredSlice]
  rw [hZero]

end PAM4D
