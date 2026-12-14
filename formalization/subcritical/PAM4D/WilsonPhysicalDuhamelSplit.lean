import PAM4D.WilsonPhysicalDuhamel
import PAM4D.WilsonEndpointSourceNorm

/-!
# Identify the physical Duhamel source with its connector split
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω : Type*} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "XT" => PAMTorus L
local notation "Z" => (V × Bool → PAMTorus L)

set_option maxHeartbeats 850000 in
/-- The source that appears in the actual moving-radius Duhamel identity
is exactly the deconvolved connector sum over daughters with one or two roots. -/
theorem wilsonLogEndpointSource_eq_split
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(XT, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) (x : Z)
    {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (ht : t < wilsonFullEnd ε ρ γ) (hcorner : t ≠ wilsonShortEnd ε ρ)
    (hθ : 0 < (u * (wilsonHeatTime ε ρ γ t : ℂ) -
      (2 * δ * wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t) ^ 2 : ℝ)).re) :
    let s := wilsonHeatTime ε ρ γ t
    let R := wilsonLogRadius ε t
    let hτ : 0 < δ * R ^ 2 := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε t) 2)
    let X (i : V) (j : ℕ) (a b : XT) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) (M i) j hτ s (A ω) a b
    let H (i : V) := compactTorusAngledWilsonConnector L ρ γ δ s u (m i)
    wilsonLogEndpointSource (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A t x =
      ∑ i, ∫ z : XT × XT, ∑ j : {ab // ab ∈ antidiagonal (n i)},
        H i (z.1 - z.2) *
          (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2 (insertUpwardEndpoints x z.1 z.2) +
            ∑ B ∈ (hierarchyRemaining i).powerset.attach,
              wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1
                (unoptionEndpoints (x ∘ wilsonBinaryExteriorIndex i B.1 (mem_powerset.mp B.2) ∘ Sum.inl, z.1)) *
              wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1)
                (unoptionEndpoints (x ∘ wilsonBinaryExteriorIndex i B.1 (mem_powerset.mp B.2) ∘ Sum.inr, z.2)))
          ∂(volume.prod volume) := by
  intro s R hτ X H
  have hs : 0 < s := wilsonHeatTime_pos hε hγ ht
  let xL (i : V) := x (i, false)
  let xR (i : V) := x (i, true)
  have hD₁ := wilsonEndpointCumulant_hasDerivAt_frozen_radius hu huRe m hG hQ M n hn A hA hMom xL xR
    hε hρ hγ hδ ht hcorner hθ
  dsimp only at hD₁
  simp only [wilsonRadius_heatTime hε hρ hγ ht] at hD₁
  obtain ⟨_, _, hD₀⟩ := wilsonStochasticEndpointPath_regular hu huRe m hG hQ M n hn hτ A hA hMom
  have hd := hasDerivAt_wilsonClock hε hρ hγ ht hcorner (hD₀ s hs x)
  have hEq := hd.unique hD₁
  change wilsonLogEndpointSource (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A t x = _ at hEq
  refine hEq.trans (Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_))
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [wilsonUpwardEndpointFamily_apply]
  congr 1
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro B _
  rw [wilsonLeftEndpointFamily_apply, wilsonRightEndpointFamily_apply]

end PAM4D
