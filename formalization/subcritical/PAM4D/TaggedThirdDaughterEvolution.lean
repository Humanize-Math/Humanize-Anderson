import PAM4D.TaggedDaughterCovarianceDegree
import PAM4D.TaggedThirdPrincipalSum

/-! Physical time derivatives of the covariance coefficients in a principal third placement. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V] [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 1300000 in
/-- The two physical daughter masses are actual covariance zero modes
throughout the clock. Differentiating each preserves its degree tuple
and incident mass. -/
theorem taggedWilsonDaughterCovariance4_hasDerivAt (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (ht : t < wilsonFullEnd ε ρ γ) (hCorner : t ≠ wilsonShortEnd ε ρ)
    (hθ : 0 < (u * (wilsonHeatTime ε ρ γ t : ℂ) -
      (2 * δ * wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t) ^ 2 : ℝ)).re)
    (i : V) (J : Finset V) (hi : i ∉ J) (hJ : J.card = 1)
    (n : ↥(insert i J) → Fin (M+1)) :
    let e := taggedWilsonTwoSlotEquiv4 J hJ
    let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
    let a := wilsonBinarySlotLabel i ∘ e
    let b (v : Fin 2) := n (wilsonBlockInsertEquiv i J hi (e v))
    let X (v : ℝ) := wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A v
    let F (v : ℝ) := taggedWilsonLeftDegreeProfile4 (P := P) (X v) i J n
    let D (v : ℝ) := taggedWilsonRightDegreeProfile4 (P := P) (X v) i J n
    let eL := e₀.trans ((e.prodCongr (Equiv.refl Bool)).trans (wilsonLeftEndpointIndex J))
    let eR := e₀.trans ((e.prodCongr (Equiv.refl Bool)).trans (wilsonRightEndpointIndex J))
    let d := wilsonLogEndpointSource (P := P) hu huRe (m ∘ a) (G ∘ a) (Q ∘ a)
      (fun _ => M) (fun v => (b v:ℕ)) (ρ := ρ) (γ := γ) hε hδ A t
    HasDerivAt (fun v => ∫ z, wilsonEndpointRelativeProfile eL (F v) z)
      (∫ z, wilsonEndpointRelativeProfile e₀ d z) t ∧
      HasDerivAt (fun v => ∫ z, wilsonEndpointRelativeProfile eR (D v) z)
      (∫ z, wilsonEndpointRelativeProfile e₀ d z) t := by
  intro e e₀ a b X F D eL eR d
  let C := wilsonLogEndpointDensity (P := P) hu huRe (m ∘ a) (G ∘ a) (Q ∘ a) (fun _ => M)
    (fun v => (b v:ℕ)) (ρ := ρ) (γ := γ) hε hδ A
  have hC (v : ℝ) : C v = wilsonSlotEndpointFamily (P := P) (X v) a (fun w => (b w:ℕ)) := rfl
  have hL₁ (v : ℝ) : wilsonEndpointRelativeProfile eL (F v) = wilsonEndpointRelativeProfile e₀ (C v) := by
    rw [hC]
    exact taggedWilsonLeftDaughter4_relative_eq_covariance (P := P) (X v) i J hi hJ n
  have hR₁ (v : ℝ) : wilsonEndpointRelativeProfile eR (D v) = wilsonEndpointRelativeProfile e₀ (C v) := by
    rw [hC]
    exact taggedWilsonRightDaughter4_relative_eq_covariance (P := P) (X v) i J hi hJ n
  have h := taggedActualCovarianceDegreeMass4_hasDerivAt hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom hu huRe
    (m ∘ a) (fun j => hG (a j)) (fun j => hQ (a j)) M b e₀ hε hρ hγ hδ ht hCorner hθ
  exact ⟨h.congr_of_eventuallyEq (.of_forall fun v => congrArg (fun f => ∫ z, f z) (hL₁ v)),
    h.congr_of_eventuallyEq (.of_forall fun v => congrArg (fun f => ∫ z, f z) (hR₁ v))⟩

end PAM4D
