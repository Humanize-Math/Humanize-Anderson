import PAM4D.WilsonSectorLogProjectedCap
import PAM4D.WilsonProjectionNorm

/-!
# Mixed-sector complementary cap controlled by the full cumulant cap
-/

open Function MeasureTheory Polynomial Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogProjectedCap_le_full (p N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB x))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
      {G Q : V → ℂ[X]}
      (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε ρ γ a t : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) (hN : 2*k-1 ≤ N)
      (ht : t < wilsonSectorFullEnd ε ρ γ a),
      wilsonSectorLogProjectedCap (P := P) p u m hu huRe hm G Q M hε hδ ρ γ a A hk t ≤
        ENNReal.ofReal C * wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a G Q M A k t := by
  obtain ⟨C,hC,hP⟩ := wilsonEndpointRelativeZeroMass_anchoredNorm_le p hδ N
  refine ⟨C,hC,?_⟩
  intro V L _ B hL W φ hφ hcφ hφM hB ξ hξ hVer A hA u m hu huRe hm G Q hG hQ M ε ρ γ a t hε k hk hN ht
  let e := wilsonCanonicalEndpointOrder k hk
  let S := wilsonRetainedSlotDegrees (Fin k) M
  let r := wilsonLogRadius ε t
  unfold wilsonSectorLogProjectedCap wilsonSectorLogArityCap wilsonFiniteArityNorm
  apply iSup_le
  intro d
  let F (n : Fin k → Fin (M+1)) := wilsonSectorLogEndpointDensity (P := P) (u ∘ d) (m ∘ d) (fun i ↦ hu (d i))
    (fun i ↦ huRe (d i)) (fun i ↦ hm (d i)) hε hδ ρ γ a (G ∘ d) (Q ∘ d) (fun _ ↦ M) (fun i ↦ (n i:ℕ)) A t
  have hPt (n : Fin k → Fin (M+1)) :
      aritySpatialScale r k * endpointAnchoredNorm r p (wilsonRelativeLift (wilsonSectorLogProjectedProfile
        (P := P) u m hu huRe hm G Q M hε hδ ρ γ a A hk t d n)) ≤
        ENNReal.ofReal C * (aritySpatialScale r k * endpointAnchoredNorm r p (F n)) := by
    let b := δ*r^2
    have hb : 0 < b := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))
    let s := wilsonSectorHeatTime ε ρ γ a t
    have hEq : F n = wilsonSectorCutoffWhiteEndpointCumulant (P := P) (u ∘ d) (m ∘ d)
        (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) hb s (G ∘ d) (Q ∘ d) (fun _ ↦ M) (fun i ↦ (n i:ℕ)) A := by
      funext z
      rw [← wilsonSectorStochasticEndpointPath_eq_white]
      unfold F wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen wilsonSectorStochasticEndpointPath
        wilsonSectorSampleEndpointPath wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
      simp only [wilsonSectorClosedGreen,if_pos ht,b,r,s]
    have hCont := wilsonSectorCutoffWhiteEndpointCumulant_continuous hL W hφ hcφ hφM hB ξ hξ hVer A hA
      (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) hb s (fun i ↦ hG (d i)) (fun i ↦ hQ (d i))
      (fun _ ↦ M) (fun i ↦ (n i:ℕ)) ⟨0,hk⟩
    have hStat := wilsonSectorCutoffWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVer A hA
      (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) hb s (fun i ↦ hG (d i)) (fun i ↦ hQ (d i))
      (fun _ ↦ M) (fun i ↦ (n i:ℕ)) ⟨0,hk⟩
    rw [mul_left_comm]
    exact mul_le_mul_left' (hP hN (wilsonLogRadius_pos hε t) e (F n) (hEq.symm ▸ hCont) (hEq.symm ▸ hStat)) _
  refine (Finset.sum_le_sum (fun n _ ↦ hPt n)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_left'
  exact le_iSup_of_le d (by simp only [wilsonSlotEndpointNorm,Fintype.card_fin]; rfl)

end PAM4D
