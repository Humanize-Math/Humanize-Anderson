import PAM4D.WilsonSectorDuhamel
import PAM4D.WilsonSectorEndpointHierarchy

/-!
# Exact physical split of the mixed-sector Duhamel source
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogEndpointSource_eq_split
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P)
    {ε ρ γ a δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hδ : 0 < δ)
    (ht : t < wilsonSectorFullEnd ε ρ γ a) (hCorner : t ≠ wilsonShortEnd ε ρ)
    (hθ : ∀ i, 0 < (u i*(wilsonSectorHeatTime ε ρ γ a t:ℂ) -
      (2*δ*(wilsonSectorRadius ρ γ a (wilsonSectorHeatTime ε ρ γ a t))^2:ℝ)).re)
    (x y : V → T) :
    let s := wilsonSectorHeatTime ε ρ γ a t
    let R := wilsonLogRadius ε t
    let hτ : 0 < δ*R^2 := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))
    let X (i : V) (ω : Ω) := wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i)
      hτ s (A ω) (x i) (y i)
    let l (i : V) (j : ℕ) (η : T) (ω : Ω) := wilsonSmoothedVertexEndpoint
      (hu i) (huRe i) (m i) (G i) (Q i) (M i) j hτ s (A ω) (x i) η
    let r (i : V) (j : ℕ) (ζ : T) (ω : Ω) := wilsonSmoothedVertexEndpoint
      (hu i) (huRe i) (m i) (G i) (Q i) (M i) j hτ s (A ω) ζ (y i)
    wilsonSectorLogEndpointSource (P := P) u m hu huRe hε hδ ρ γ a G Q M n A t
      (fun p ↦ if p.2 then y p.1 else x p.1) =
      ∑ i, ∫ z : T × T, ∑ j : {ab // ab ∈ antidiagonal (n i)},
        compactTorusSectorWilsonConnector L ρ γ δ a s (u i) (m i) (z.1-z.2) *
          (wilsonTwoRootDensity (P := P) X (l i j.1.1 z.1) (r i j.1.2 z.2)
            (hierarchyRemaining i) +
            ∑ B ∈ (hierarchyRemaining i).powerset,
              wilsonOneRootDensity (P := P) X (l i j.1.1 z.1) B *
                wilsonOneRootDensity (P := P) X (r i j.1.2 z.2) (hierarchyRemaining i \ B))
        ∂(volume.prod volume) := by
  intro s R hτ X l r
  let z (p : V × Bool) := if p.2 then y p.1 else x p.1
  have hs : 0 < s := wilsonSectorHeatTime_pos hε hγ ha ht
  obtain ⟨_,_,hD⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn hτ A hAM hMom
  have hD' := (hD s hs z).scomp t (wilsonSectorHeatTime_hasDerivAt hε hρ hγ ha ht hCorner)
  have hSplit := wilsonSectorEndpointCumulant_hasDerivAt_frozen_radius u m hu huRe hG hQ M n hn A hAM hMom
    x y hε hρ hγ ha hδ ht hCorner hθ
  dsimp only at hSplit
  simp only [wilsonSectorRadius_heatTime hε hρ hγ ha ht] at hSplit
  have hD'' : HasDerivAt
      (fun v ↦ uvOrderedCumulant P (fun i ω ↦ wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i)
        (M i) (n i) hτ (wilsonSectorHeatTime ε ρ γ a v) (A ω) (x i) (y i)))
      (wilsonSectorJacobian ρ γ a s •
        wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n hτ A (s,z)) t := by
    simpa only [Function.comp_def,z,wilsonSectorStochasticEndpointPath,wilsonSectorSampleEndpointPath,
      Bool.false_eq_true,if_false,if_true] using hD'
  exact hD''.unique hSplit

end PAM4D
