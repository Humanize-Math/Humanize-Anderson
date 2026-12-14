import FixedMass.RareCenterLocalGeometry
import FixedMass.RareAddedChartGeometry
import FixedMass.RareCandidateCoverage

/-! The exact physical coefficient agrees on a compact window with the
locally selected lifted active centers whenever the Poisson cover holds. -/

open Function MeasureTheory Metric PAM4D Set
open scoped Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def rarePhysicalAddedCoefficient {n : ℕ} (ρ η B δ : ℝ) (centers : Fin n → UnitTorus)
    (marks : Fin n → ℝ) (energy : UnitTorus → ℝ) (x : Coordinates 4) : ℝ :=
  ρ^2*addScreeningPotential (ρ*η) (B*(ρ*η)) δ centers marks energy (torusProjection4 1 (ρ • x))

theorem rarePhysicalAddedCoefficient_measurable {n : ℕ} (ρ η B δ : ℝ)
    (centers : Fin n → UnitTorus) (marks : Fin n → ℝ) (energy : UnitTorus → ℝ) :
    Measurable (rarePhysicalAddedCoefficient ρ η B δ centers marks energy) := by
  have h : Measurable (fun x : Coordinates 4 => torusProjection4 1 (ρ • x)) :=
    (torusProjection4_measurePreserving 1).measurable.comp
      ((continuous_const.smul continuous_id).measurable)
  exact measurable_const.mul ((measurable_addScreeningPotential _ _ _ _ _ _).comp h)

theorem norm_rarePhysicalAddedCoefficient_le {n : ℕ} {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (B δ : ℝ) (centers : Fin n → UnitTorus) (marks : Fin n → ℝ) (energy : UnitTorus → ℝ)
    (x : Coordinates 4) :
    ‖rarePhysicalAddedCoefficient ρ η B δ centers marks energy x‖ ≤ 2*η⁻¹ ^ (2 : ℕ) := by
  rw [rarePhysicalAddedCoefficient,norm_mul,Real.norm_of_nonneg (sq_nonneg ρ),
    Real.norm_of_nonneg (addScreeningPotential_nonneg _ _ _ _ _ _ _)]
  refine (mul_le_mul_of_nonneg_left (addScreeningPotential_le _ _ _ _ _ _ _) (sq_nonneg ρ)).trans_eq ?_
  field_simp [hρ.ne',hη.ne'] <;> ring

theorem rarePhysicalAddedCoefficient_eq_window_of_no_hole
    (q : ScreeningRadius) (w : UnitTorusCandidate) {ρ η B R M : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (hWidth : q.width = B*(ρ*η))
    (δ : ℝ) (energy : UnitTorus → ℝ)
    (hGood : w ∉ hasLocalUncoveredCandidatePoint q (0 : UnitTorus) (ρ*R))
    (hInside : ρ*(R+2*B*η) < 1/2) (hM : R+2*B*η ≤ M) :
    let c (i : Fin w.1) := (w.2 i).1
    let a (i : Fin w.1) := (w.2 i).2
    let A := rareLiftedActiveCenters δ c a energy (fun j => rareCandidateLift ρ (c j))
    ∀ x ∈ closedBall 0 R, rarePhysicalAddedCoefficient ρ η B δ c a energy x =
      rareAddedPotential (A ∩ closedBall 0 M) η B x := by
  classical
  intro c a A x hx
  have hxNorm : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hP : torusProjection4 1 (ρ • x) ∈ closedBall (0 : UnitTorus) (ρ*R) := by
    rw [mem_closedBall]
    have h := unitTorusProjection_dist_le_inf_norm (ρ • x) (0 : Coordinates 4)
    have hZero : torusProjection4 1 (0 : Coordinates 4) = (0 : UnitTorus) := by
      ext i
      exact rfl
    rw [hZero,sub_zero,norm_smul,Real.norm_of_nonneg hρ.le] at h
    exact h.trans (mul_le_mul_of_nonneg_left hxNorm hρ.le)
  have hCover : ∃ i, dist (torusProjection4 1 (ρ • x)) (c i) ≤ (B*(ρ*η))/8 := by
    by_contra! h
    apply hGood
    refine ⟨_,hP,fun i => ?_⟩
    rw [hWidth]
    exact h i
  have hSmall : ρ*(‖x‖+2*B*η) < 1/2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hxNorm]) hρ.le).trans_lt hInside
  exact (rareAddedPotential_eq_rescaled_covered_centeredChart hρ hη δ c a energy x hSmall hCover).trans
    (rareAddedPotential_inter_closedBall_eq
      (isCompact_rareLiftedActiveCenters δ c a energy _) η B hx hM).symm

end FixedMass
