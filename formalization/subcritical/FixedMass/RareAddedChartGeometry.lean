import FixedMass.RareAddedPhysicalRescale
import FixedMass.RareCenteredSmoothTest
import FixedMass.ScreeningPeriodicGrid

/-! Equality of the physical and lifted candidate balls on the interior
of a centered rare chart. -/

open AddCircle Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def rareCandidateLift (ρ : ℝ) (c : UnitTorus) : Coordinates 4 :=
  ρ⁻¹ • rareCenteredRepresentative 1 c

theorem unitTorusProjection_dist_le_inf_norm (x y : Coordinates 4) :
    dist (torusProjection4 1 x) (torusProjection4 1 y) ≤ ‖x-y‖ := by
  apply (dist_pi_le_iff (norm_nonneg _)).2
  intro j
  change dist ((x j : ℝ) : AddCircle (1 : ℝ)) ((y j : ℝ) : AddCircle (1 : ℝ)) ≤ _
  rw [dist_eq_norm,← AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm : ‖((x j-y j : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖x j-y j‖).trans
    (norm_le_pi_norm (x-y) j)

theorem rareCandidateLift_dist_le_iff {ρ d : ℝ} (hρ : 0 < ρ)
    (x : Coordinates 4) (c : UnitTorus) (hInside : ρ*(‖x‖+d) < 1/2) :
    dist (torusProjection4 1 (ρ • x)) c ≤ ρ*d ↔ dist x (rareCandidateLift ρ c) ≤ d := by
  let p := torusProjection4 1 (ρ • x)
  let y := rareCenteredRepresentative 1 c
  have hY : torusProjection4 1 y = c := torusProjection4_rareCenteredRepresentative 1 c
  have hLift : ρ • rareCandidateLift ρ c = y := by
    change ρ • (ρ⁻¹ • y) = _
    rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]
  constructor
  · intro hNear
    obtain ⟨a,b,ha,hb,hDist⟩ := exists_balanced_unitTorus_lift p c
    obtain ⟨k,hk⟩ := torusProjection4_eq_lift 1 (show torusProjection4 1 a = torusProjection4 1 (ρ • x) from ha)
    let b' := b-gridPoint 1 k
    have hb' : torusProjection4 1 b' = c := by
      have h := torusProjection4_add_grid 1 b' k
      have hEq : b'+gridPoint 1 k = b := by dsimp [b']; abel
      rw [hEq,hb] at h
      exact h.symm
    have hDelta : b'-ρ • x = b-a := by
      rw [hk]
      dsimp [b']
      abel
    have hD : ‖b'-ρ • x‖ ≤ ρ*d := by
      rw [hDelta]
      exact hDist.trans ((dist_comm c p).le.trans hNear)
    have hbNorm : ‖b'‖ < 1/2 := by
      have h' := norm_sub_le_norm_sub_add_norm_sub b' (ρ • x) (0 : Coordinates 4)
      rw [sub_zero,sub_zero,norm_smul,Real.norm_of_nonneg hρ.le] at h'
      nlinarith only [h',hD,hInside]
    have hbCell : b' ∈ centeredFundamentalCell4 1 := by
      intro i _
      have hi := (norm_le_pi_norm b' i).trans_lt hbNorm
      change |b' i| < 1/2 at hi
      exact ⟨by linarith only [(abs_lt.mp hi).1],(abs_lt.mp hi).2⟩
    have hbRep : b' = y := by
      have h := rareCenteredRepresentative_projection 1 hbCell
      rw [hb'] at h
      exact h.symm
    rw [hbRep,← hLift,← smul_sub,norm_smul,Real.norm_of_nonneg hρ.le] at hD
    rw [dist_comm,dist_eq_norm]
    exact le_of_mul_le_mul_left hD hρ
  · intro h
    rw [dist_eq_norm] at h
    rw [← hY]
    have h' : ‖ρ • x-y‖ ≤ ρ*d := by
      rw [← hLift,← smul_sub,norm_smul,Real.norm_of_nonneg hρ.le]
      exact mul_le_mul_of_nonneg_left h hρ.le
    exact (unitTorusProjection_dist_le_inf_norm (ρ • x) y).trans h'

theorem rareAddedPotential_eq_rescaled_covered_centeredChart {n : ℕ} {ρ η B : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (δ : ℝ) (centers : Fin n → UnitTorus) (marks : Fin n → ℝ)
    (energy : UnitTorus → ℝ) (x : Coordinates 4) (hInside : ρ*(‖x‖+2*B*η) < 1/2)
    (hCovered : ∃ i, dist (torusProjection4 1 (ρ • x)) (centers i) ≤ (B*(ρ*η))/8) :
    ρ^2*addScreeningPotential (ρ*η) (B*(ρ*η)) δ centers marks energy (torusProjection4 1 (ρ • x)) =
      rareAddedPotential (rareLiftedActiveCenters δ centers marks energy (fun i => rareCandidateLift ρ (centers i))) η B x := by
  refine rareAddedPotential_eq_rescaled_covered_screening hρ hη δ centers marks energy
    (fun i => rareCandidateLift ρ (centers i)) x _ (fun i => ?_) hCovered
  rw [show 2*(B*(ρ*η)) = ρ*(2*B*η) by ring]
  exact rareCandidateLift_dist_le_iff hρ x (centers i) (by linarith only [hInside])

end FixedMass
