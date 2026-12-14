import PAM4D.TaggedEndpointPhysicalDerivative
import PAM4D.WilsonSourceSum

/-! Identification of the integrated tested split and the complete Wilson connector sum. -/

open Function MeasureTheory Finset Set
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V] {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 850000 in
theorem wilsonEndpointSourceWithConnector4_eq_complete {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (A : Ω → C(T,ℂ)) (H : V → T → ℂ) (hH : ∀ i, Continuous (H i)) :
    let X (i : V) (j : ℕ) (x y : T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) (M i) j hτ s (A ω) x y
    (∀ i (j : WilsonDegreeSplit n i), Continuous (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2)) →
    (∀ i (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i),
      Continuous (wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1)) →
    (∀ i (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i),
      Continuous (wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1))) →
    ∀ z : V×Bool → T,
      wilsonEndpointSourceWithConnector4 (P := P) hu huRe m G Q M n hτ s A
        (fun i => z (i,false)) (fun i => z (i,true)) H =
        wilsonCompleteConnectorSum (P := P) X H n z := by
  intro X hU hL hR z
  have hB (i : V) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖H i z‖ ≤ K := by
    obtain ⟨K,hK⟩ := (isCompact_range (hH i).norm).bddAbove
    exact ⟨K,(norm_nonneg (H i 0)).trans (hK (mem_range_self 0)),fun z => hK (mem_range_self z)⟩
  rw [wilsonCompleteConnectorSum_eq_integral X H n (fun i => (hH i).measurable) hB hU hL hR]
  unfold wilsonEndpointSourceWithConnector4
  dsimp only
  simp only [wilsonUpwardEndpointFamily_apply,wilsonLeftEndpointFamily_apply,wilsonRightEndpointFamily_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  rw [← Finset.sum_attach]

end PAM4D
