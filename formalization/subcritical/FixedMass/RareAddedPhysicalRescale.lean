import FixedMass.RareAddedPotentialLimit
import FixedMass.Screening

/-! The exact added potential after rescaling, on points covered by
candidate centers in the original screening rule. -/

open Function MeasureTheory Metric PAM4D Set
open scoped ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def rareLiftedActiveCenters {X : Type*} {n : ℕ} (δ : ℝ)
    (centers : Fin n → X) (marks : Fin n → ℝ) (energy : X → ℝ)
    (lift : Fin n → Coordinates 4) : Set (Coordinates 4) :=
  lift '' {j | marks j ≤ activationProbability δ (energy (centers j))}

theorem isCompact_rareLiftedActiveCenters {X : Type*} {n : ℕ} (δ : ℝ)
    (centers : Fin n → X) (marks : Fin n → ℝ) (energy : X → ℝ)
    (lift : Fin n → Coordinates 4) :
    IsCompact (rareLiftedActiveCenters δ centers marks energy lift) :=
  ((Set.toFinite _).image lift).isCompact

theorem rareAddedRegion_iff_covered_screeningRegion {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {ρ η B : ℝ} (δ : ℝ) (centers : Fin n → X) (marks : Fin n → ℝ)
    (energy : X → ℝ) (lift : Fin n → Coordinates 4) (x : Coordinates 4) (p : X)
    (hRadius : ∀ i, dist p (centers i) ≤ 2*(B*(ρ*η)) ↔ dist x (lift i) ≤ 2*B*η)
    (hCovered : ∃ i, dist p (centers i) ≤ (B*(ρ*η))/8) :
    p ∈ screeningRegion (B*(ρ*η)) δ centers marks energy ↔
      x ∈ rareAddedRegion (rareLiftedActiveCenters δ centers marks energy lift) (2*B*η) := by
  let A := rareLiftedActiveCenters δ centers marks energy lift
  have hClosed : IsClosed A := (isCompact_rareLiftedActiveCenters δ centers marks energy lift).isClosed
  constructor
  · intro hp
    rcases hp with ⟨i,hi,hr⟩ | hHole
    · have hA : lift i ∈ A := ⟨i,hi,rfl⟩
      exact ⟨⟨lift i,hA⟩,(infDist_le_dist_of_mem hA).trans ((hRadius i).1 hr)⟩
    · obtain ⟨i,hi⟩ := hCovered
      exact ((not_lt_of_ge hi) (hHole i)).elim
  · intro hx
    obtain ⟨y,hy,hNear⟩ := hClosed.exists_infDist_eq_dist hx.1 x
    obtain ⟨i,hi,rfl⟩ := hy
    exact Or.inl ⟨i,hi,(hRadius i).2 (hNear ▸ hx.2)⟩

theorem rareAddedPotential_eq_rescaled_covered_screening {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {ρ η B : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (δ : ℝ) (centers : Fin n → X) (marks : Fin n → ℝ)
    (energy : X → ℝ) (lift : Fin n → Coordinates 4) (x : Coordinates 4) (p : X)
    (hRadius : ∀ i, dist p (centers i) ≤ 2*(B*(ρ*η)) ↔ dist x (lift i) ≤ 2*B*η)
    (hCovered : ∃ i, dist p (centers i) ≤ (B*(ρ*η))/8) :
    ρ^2*addScreeningPotential (ρ*η) (B*(ρ*η)) δ centers marks energy p =
      rareAddedPotential (rareLiftedActiveCenters δ centers marks energy lift) η B x := by
  have h := rareAddedRegion_iff_covered_screeningRegion δ centers marks energy lift x p hRadius hCovered
  classical
  by_cases hp : p ∈ screeningRegion (B*(ρ*η)) δ centers marks energy
  · rw [addScreeningPotential,if_pos hp,rareAddedPotential,indicator_of_mem (h.mp hp)]
    field_simp [hρ.ne',hη.ne']
    ring
  · rw [addScreeningPotential,if_neg hp,rareAddedPotential,
      indicator_of_not_mem (fun hx => hp (h.mpr hx)),mul_zero]

end FixedMass
