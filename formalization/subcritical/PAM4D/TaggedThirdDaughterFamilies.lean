import PAM4D.TaggedThirdDaughterEvolutionCaps
import PAM4D.TaggedActualThirdPrincipalDuhamel

/-! Absolute degree families for the actual covariance daughters of a third profile. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local instance taggedThirdDaughterFamiliesFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

def taggedThirdDaughterMassFamily4 (X : Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (right : Bool) (i : Fin 3) (J : Finset (Fin 3)) (hJ : J.card = 1)
    (n : ↥(insert i J) → Fin (M+1)) : ℂ :=
  let e := wilsonCanonicalEndpointOrder 2 (by decide)
  let a := (taggedWilsonTwoSlotEquiv4 J hJ).prodCongr (Equiv.refl Bool)
  if right then ∫ z, wilsonEndpointRelativeProfile (e.trans (a.trans (wilsonRightEndpointIndex J)))
    (taggedWilsonRightDegreeProfile4 (P := P) X i J n) z
  else ∫ z, wilsonEndpointRelativeProfile (e.trans (a.trans (wilsonLeftEndpointIndex J)))
    (taggedWilsonLeftDegreeProfile4 (P := P) X i J n) z

def taggedThirdDaughterTangentFamily4 (m : Fin 3 → ℂ) (G Q : Fin 3 → ℂ[X]) (M : ℕ)
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ))
    (i : Fin 3) (J : Finset (Fin 3)) (hi : i ∉ J) (hJ : J.card = 1)
    (n : ↥(insert i J) → Fin (M+1)) (v : ℝ) : ℂ :=
  let e := wilsonCanonicalEndpointOrder 2 (by decide)
  let a := taggedWilsonTwoSlotEquiv4 J hJ
  let label := wilsonBinarySlotLabel i ∘ a
  let d := fun k => (n (wilsonBlockInsertEquiv i J hi (a k)):ℕ)
  ∫ z, wilsonEndpointRelativeProfile e
    (wilsonLogEndpointSource (P := P) (u := 1) (by simp) (by simp) (m ∘ label) (G ∘ label) (Q ∘ label)
      (fun _ => M) d (ρ := ρ) (γ := γ) hε hδ A v) z

set_option maxHeartbeats 2600000 in
theorem taggedThirdDaughterFamilies4_actual_caps (p : ℕ) {ρ γ δ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
      (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
      (m : Fin 3 → ℂ) (hm : ∀ i, 1 ≤ (m i).re)
      {G Q : Fin 3 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε t : ℝ} (hε : 0 < ε) (ht : t < wilsonShortEnd ε ρ)
      (i : Fin 3) (J : Finset (Fin 3)) (hi : i ∉ J) (hJ : J.card = 1),
      let X := wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A t
      let Y := wilsonLogArityCap (P := P) p (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A
      let S := wilsonRetainedSlotDegrees (↥(insert i J)) M
      ∀ {x₁ x₂ x₃ : ℝ}, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ →
      Y 1 t ≤ ENNReal.ofReal x₁ → Y 2 t ≤ ENNReal.ofReal x₂ → Y 3 t ≤ ENNReal.ofReal x₃ →
      (∀ side, (∑ n ∈ S, ‖taggedThirdDaughterMassFamily4 (P := P) X M side i J hJ n‖) ≤ x₂) ∧
        (∑ n ∈ S, ‖taggedThirdDaughterTangentFamily4 (P := P) m G Q M
          (ρ := ρ) (γ := γ) hε hδ A i J hi hJ n t‖) ≤ C*(x₃+2*x₁*x₂) := by
  obtain ⟨C,hC,hCap⟩ := taggedWilsonDaughterCovariance4_caps (P := P) (V := Fin 3) p hρ hρ₁ hγ hδ
    (c := 1) (by norm_num) le_rfl hSmall
  refine ⟨C,hC,?_⟩
  intro L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom m hm G Q hG hQ M ε t hε ht i J hi hJ X Y S
    x₁ x₂ x₃ hx₁ hx₂ hx₃ h₁ h₂ h₃
  have htF : t < wilsonFullEnd ε ρ γ := ht.trans (by unfold wilsonFullEnd; exact lt_add_of_pos_right _ (by positivity))
  have h := hCap hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom (u := 1) (by simp) (by simp)
    m (by simpa only [mul_one] using hm) hG hQ M hε htF ht.ne i J hi hJ
  constructor
  · intro side
    rw [← ENNReal.ofReal_le_ofReal_iff hx₂,ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [ofReal_norm_eq_enorm]
    cases side
    · exact h.1.trans h₂
    · exact h.2.1.trans h₂
  · rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [ofReal_norm_eq_enorm]
    refine h.2.2.trans ?_
    rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add hx₃ (by positivity),
      mul_assoc (2:ℝ) x₁ x₂,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul hx₁]
    norm_num only [ENNReal.ofReal_ofNat]
    gcongr

end PAM4D
