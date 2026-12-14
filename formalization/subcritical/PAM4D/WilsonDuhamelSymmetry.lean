import PAM4D.WilsonPhysicalDuhamel
import PAM4D.WilsonCutoffParity

/-!
# Spatial inversion and translation on both sides of Duhamel
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω : Type*} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "XT" => PAMTorus L
local notation "Z" => (V × Bool → PAMTorus L)

set_option maxHeartbeats 600000 in
/-- The two spatial symmetries of the actual phase-space densities also
hold for the endpoint tangent before the Wilson clock is introduced. -/
theorem wilsonStochasticEndpointTangent_stationary_even (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure XT) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : XT → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(XT, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t)
    (root : V) :
    let D (z : Z) := wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n hτ A (t, z)
    (∀ a z, D (fun j ↦ a + z j) = D z) ∧ (∀ z, D (-z) = D z) := by
  intro D
  let F := wilsonStochasticEndpointPath (P := P) hu huRe m G Q M n hτ A
  obtain ⟨_, _, hD⟩ :=
    wilsonStochasticEndpointPath_regular hu huRe m hG hQ M n hn hτ A hAM hMom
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
    simp only [F, wilsonStochasticEndpointPath_eq_white]
    exact wilsonWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
      m hτ s hG hQ M n root a z
  · intro z
    apply hPath
    intro s
    simp only [F, wilsonStochasticEndpointPath_eq_white]
    exact wilsonWhiteEndpointCumulant_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
      m hτ s hG hQ M n root z

end PAM4D
