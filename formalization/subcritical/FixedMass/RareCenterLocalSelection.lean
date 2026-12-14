import FixedMass.RareCenterSelection
import FixedMass.RareAddedChartGeometry

/-! Local center extraction for the exact lifted screening regions. -/

open Filter Function Metric PAM4D Set TopologicalSpace
open scoped Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- Every fixed physical screening scale admits local limits of its actual
active centers along the same subsequence. -/
theorem exists_subsequence_lifted_active_centers_locally
    (count : ℕ → ℕ → ℕ) (ρ : ℕ → ℝ) (δ : ℝ)
    (center : ∀ i n, Fin (count i n) → UnitTorus) (mark : ∀ i n, Fin (count i n) → ℝ)
    (energy : ℕ → ℕ → UnitTorus → ℝ) :
    let A (i R n : ℕ) :=
      rareLiftedActiveCenters δ (center i n) (mark i n) (energy i n)
        (fun j => rareCandidateLift (ρ n) (center i n j)) ∩ closedBall 0 (R : ℝ)
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ i R : ℕ,
      (∀ᶠ n in atTop, A i R (θ n) = ∅) ∨
        ∃ (B : ℕ → NonemptyCompacts (Coordinates 4)) (L : NonemptyCompacts (Coordinates 4)),
          (∀ᶠ n in atTop, (B n : Set (Coordinates 4)) = A i R (θ n)) ∧
          (L : Set (Coordinates 4)) ⊆ closedBall 0 (R : ℝ) ∧
          Tendsto (fun n => hausdorffDist (B n : Set (Coordinates 4)) L) atTop (𝓝 0) := by
  intro A
  let K (p : ℕ × ℕ) : Set (Coordinates 4) := closedBall 0 (p.2 : ℝ)
  have hA (p : ℕ × ℕ) (n : ℕ) : IsCompact (A p.1 p.2 n) :=
    (isCompact_rareLiftedActiveCenters _ _ _ _ _).inter_right isClosed_closedBall
  obtain ⟨θ,hθ,hLim⟩ := exists_subsequence_active_centers_countable
    (fun p : ℕ × ℕ => A p.1 p.2) hA K (fun p => isCompact_closedBall _ _)
    (fun _ _ => inter_subset_right)
  exact ⟨θ,hθ,fun i R => hLim (i,R)⟩

end FixedMass
