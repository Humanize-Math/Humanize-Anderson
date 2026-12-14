import PAM4D.TaggedThirdDaughterEvolution

/-! Absolute degreewise covariance mass and derivative bounds on a Wilson daughter. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V] [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem taggedWilsonDaughterCovariance4_caps (p : ℕ) {ρ γ δ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ c/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
      (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
      {u : ℂ} (hu : ‖u‖ = 1) (huSector : c ≤ u.re) (m : V → ℂ) (hm : ∀ i, 1 ≤ (m i*u).re)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε t : ℝ} (hε : 0 < ε) (ht : t < wilsonFullEnd ε ρ γ) (hCorner : t ≠ wilsonShortEnd ε ρ)
      (i : V) (J : Finset V) (hi : i ∉ J) (hJ : J.card = 1),
      let huRe := hc.trans_le huSector
      let er := taggedWilsonTwoSlotEquiv4 J hJ
      let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
      let a := wilsonBinarySlotLabel i ∘ er
      let e := er.trans (wilsonBlockInsertEquiv i J hi)
      let X := wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A t
      let Y := wilsonLogArityCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A
      let eL := e₀.trans ((er.prodCongr (Equiv.refl Bool)).trans (wilsonLeftEndpointIndex J))
      let eR := e₀.trans ((er.prodCongr (Equiv.refl Bool)).trans (wilsonRightEndpointIndex J))
      let F (n : ↥(insert i J) → Fin (M+1)) := ∫ z,
        wilsonEndpointRelativeProfile eL (taggedWilsonLeftDegreeProfile4 (P := P) X i J n) z
      let G' (n : ↥(insert i J) → Fin (M+1)) := ∫ z,
        wilsonEndpointRelativeProfile eR (taggedWilsonRightDegreeProfile4 (P := P) X i J n) z
      let D (n : ↥(insert i J) → Fin (M+1)) := ∫ z, wilsonEndpointRelativeProfile e₀
        (wilsonLogEndpointSource (P := P) hu huRe (m ∘ a) (G ∘ a) (Q ∘ a) (fun _ => M)
          (fun v => (n (e v):ℕ)) (ρ := ρ) (γ := γ) hε hδ A t) z
      (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i J)) M, ‖F n‖ₑ) ≤ Y 2 t ∧
      (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i J)) M, ‖G' n‖ₑ) ≤ Y 2 t ∧
      (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i J)) M, ‖D n‖ₑ) ≤ ENNReal.ofReal C*(Y 3 t+2*(Y 1 t*Y 2 t)) := by
  obtain ⟨C,hC,hCap⟩ := taggedActualCovarianceDegreeMass4_caps (P := P) p hρ hρ₁ hγ hδ hc hc₁ hSmall
  refine ⟨C,hC,?_⟩
  intro L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u hu huSector m hm G Q hG hQ M ε t hε ht hCorner
    i J hi hJ huRe er e₀ a e X Y eL eR F G' D
  let F₂ (n : Fin 2 → Fin (M+1)) := wilsonLogEndpointDensity (P := P) hu huRe (m ∘ a) (G ∘ a) (Q ∘ a)
    (fun _ => M) (fun v => (n v:ℕ)) (ρ := ρ) (γ := γ) hε hδ A t
  let D₂ (n : Fin 2 → Fin (M+1)) := wilsonLogEndpointSource (P := P) hu huRe (m ∘ a) (G ∘ a) (Q ∘ a)
    (fun _ => M) (fun v => (n v:ℕ)) (ρ := ρ) (γ := γ) hε hδ A t
  let b₁ (n : Fin 2 → Fin (M+1)) := ∫ z, wilsonEndpointRelativeProfile e₀ (F₂ n) z
  let b₂ (n : Fin 2 → Fin (M+1)) := ∫ z, wilsonEndpointRelativeProfile e₀ (D₂ n) z
  have hL₁ (n) : F n = b₁ (n ∘ e) := by
    exact congrArg (fun f => ∫ z, f z) (taggedWilsonLeftDaughter4_relative_eq_covariance (P := P) X i J hi hJ n)
  have hR₁ (n) : G' n = b₁ (n ∘ e) := by
    exact congrArg (fun f => ∫ z, f z) (taggedWilsonRightDaughter4_relative_eq_covariance (P := P) X i J hi hJ n)
  have hD₁ (n) : D n = b₂ (n ∘ e) := rfl
  have h := hCap hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom hu huSector m hm hG hQ M hε ht hCorner a e₀
  simp_rw [hL₁,hR₁,hD₁,wilsonRetainedSlotDegrees_sum_relabel M e (fun n => ‖b₁ n‖ₑ),
    wilsonRetainedSlotDegrees_sum_relabel M e (fun n => ‖b₂ n‖ₑ)]
  exact ⟨h.1,h.1,h.2⟩

end PAM4D
