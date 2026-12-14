import FixedMass.RareRayleighCompactChoice
import FixedMass.RareMarkedActualAddition
import FixedMass.RareCenterLocalSelection
import FixedMass.RareSelection

/-! The Rayleigh functions, the active centers, and the prescribed rare
event exclusions can all be taken on the same physical sample sequence. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 450000
set_option maxRecDepth 3000

def RareRayleighScales.subsequence (d : RareRayleighScales) (θ : ℕ → ℕ) (hθ : StrictMono θ) :
    RareRayleighScales where
  L := d.L ∘ θ
  τ := fun j n => d.τ j (θ n)
  η := d.η
  hL₀ := fun n => d.hL₀ (θ n)
  hτ₀ := fun j n => d.hτ₀ j (θ n)
  hη₀ := d.hη₀
  hη₁ := d.hη₁
  hL := d.hL.comp hθ.tendsto_atTop
  hη := d.hη
  hs := fun j => (d.hs j).comp hθ.tendsto_atTop

theorem RareRayleighScales.tendsto_centeredMarkedGram_subsequence
    (d : RareRayleighScales) (θ : ℕ → ℕ) (hθ : StrictMono θ)
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (U : ℕ → ℕ → UnitTorusOperator)
    (x y : EuclideanRealL2) {s : ℝ}
    (h : Tendsto (fun p => ⟪x,d.centeredMarkedGram hm hα U p y⟫_ℝ) rareIteratedLimit (𝓝 s)) :
    Tendsto (fun p => ⟪x,(d.subsequence θ hθ).centeredMarkedGram hm hα (fun j n => U j (θ n)) p y⟫_ℝ)
      rareIteratedLimit (𝓝 s) := by
  have h' := h.comp (tendsto_rareIterated_subsequence θ hθ)
  dsimp only [Function.comp_def,subsequence,centeredMarkedGram] at h' ⊢
  with_reducible exact h'

theorem exists_normalized_rayleigh_weak_subsequence_with_lifted_centers
    (u : ℕ → EuclideanRealL2) (hu : ∀ n, ‖u n‖ = 1)
    (count : ℕ → ℕ → ℕ) (ρ : ℕ → ℝ) (δ : ℝ)
    (center : ∀ i n, Fin (count i n) → UnitTorus) (mark : ∀ i n, Fin (count i n) → ℝ)
    (energy : ℕ → ℕ → UnitTorus → ℝ) :
    let C (i R n : ℕ) :=
      rareLiftedActiveCenters δ (center i n) (mark i n) (energy i n)
        (fun j => rareCandidateLift (ρ n) (center i n j)) ∩ closedBall 0 (R : ℝ)
    ∃ (θ : ℕ → ℕ) (e : EuclideanRealL2), StrictMono θ ∧ ‖e‖ ≤ 1 ∧
      (∀ k, Tendsto (fun n => ⟪k,u (θ n)⟫_ℝ) atTop (𝓝 ⟪k,e⟫_ℝ)) ∧ ∀ i R : ℕ,
      (∀ᶠ n in atTop, C i R (θ n) = ∅) ∨
        ∃ (B : ℕ → NonemptyCompacts (Coordinates 4)) (S : NonemptyCompacts (Coordinates 4)),
          (∀ᶠ n in atTop, (B n : Set (Coordinates 4)) = C i R (θ n)) ∧
          (S : Set (Coordinates 4)) ⊆ closedBall 0 (R : ℝ) ∧
          Tendsto (fun n => hausdorffDist (B n : Set (Coordinates 4)) S) atTop (𝓝 0) := by
  intro C
  obtain ⟨θ,e,hθ,he,hWeak⟩ := exists_normalized_rayleigh_weak_subsequence u hu
  obtain ⟨σ,hσ,hCenters⟩ := exists_subsequence_lifted_active_centers_locally
    (fun i n => count i (θ n)) (ρ ∘ θ) δ (fun i n => center i (θ n))
    (fun i n => mark i (θ n)) (fun i n => energy i (θ n))
  refine ⟨θ ∘ σ,e,hθ.comp hσ,he,fun k => (hWeak k).comp hσ.tendsto_atTop,?_⟩
  exact hCenters

/-- Every fixed excluded event remains excluded along the same samples
used to take the normalized weak limit and all local center limits. -/
theorem exists_rareRayleigh_shared_sample_selection
    {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (cost : ℝ)
    (E : ℕ → Set Ω) (Bad : ℕ → ℕ → Set Ω)
    (hE : ∀ a > cost, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*L n)) ≤ P n (E n))
    (hBad : ∀ j, ∃ b > cost, ∀ᶠ n in atTop, P n (Bad j n) ≤ ENNReal.ofReal (Real.exp (-b*L n)))
    (u : ℕ → Ω → EuclideanRealL2) (hu : ∀ n ω, ω ∈ E n → ‖u n ω‖ = 1)
    (count : ℕ → ℕ → Ω → ℕ) (ρ : ℕ → ℝ) (δ : ℝ)
    (center : ∀ i n ω, Fin (count i n ω) → UnitTorus) (mark : ∀ i n ω, Fin (count i n ω) → ℝ)
    (energy : ℕ → ℕ → Ω → UnitTorus → ℝ) :
    let C (i R n : ℕ) (ω : Ω) :=
      rareLiftedActiveCenters δ (center i n ω) (mark i n ω) (energy i n ω)
        (fun j => rareCandidateLift (ρ n) (center i n ω j)) ∩ closedBall 0 (R : ℝ)
    ∃ (θ : ℕ → ℕ) (ω : ℕ → Ω) (e : EuclideanRealL2), StrictMono θ ∧
      (∀ n, ω n ∈ E (θ n)) ∧ (∀ j, ∀ᶠ n in atTop, ω n ∉ Bad j (θ n)) ∧ ‖e‖ ≤ 1 ∧
      (∀ k, Tendsto (fun n => ⟪k,u (θ n) (ω n)⟫_ℝ) atTop (𝓝 ⟪k,e⟫_ℝ)) ∧ ∀ i R : ℕ,
      (∀ᶠ n in atTop, C i R (θ n) (ω n) = ∅) ∨
        ∃ (B : ℕ → NonemptyCompacts (Coordinates 4)) (S : NonemptyCompacts (Coordinates 4)),
          (∀ᶠ n in atTop, (B n : Set (Coordinates 4)) = C i R (θ n) (ω n)) ∧
          (S : Set (Coordinates 4)) ⊆ closedBall 0 (R : ℝ) ∧
          Tendsto (fun n => hausdorffDist (B n : Set (Coordinates 4)) S) atTop (𝓝 0) := by
  intro C
  obtain ⟨θ,ω,hθ,hSel⟩ := select_outside_exponential_exclusions P L hL cost E (fun _ => Bad)
    hE (fun _ => hBad)
  obtain ⟨σ,e,hσ,he,hWeak,hCenters⟩ := exists_normalized_rayleigh_weak_subsequence_with_lifted_centers
    (fun n => u (θ n) (ω n)) (fun n => hu (θ n) (ω n) (hSel n).1)
    (fun i n => count i (θ n) (ω n)) (ρ ∘ θ) δ
    (fun i n => center i (θ n) (ω n)) (fun i n => mark i (θ n) (ω n))
    (fun i n => energy i (θ n) (ω n))
  refine ⟨θ ∘ σ,ω ∘ σ,e,hθ.comp hσ,fun n => (hSel (σ n)).1,?_,he,hWeak,hCenters⟩
  intro j
  exact ((tendsto_atTop.1 hσ.tendsto_atTop) j).mono fun n hn => (hSel (σ n)).2 j hn

end FixedMass
