import FixedMass.PhysicalCoupledCountedRadii
import FixedMass.PhysicalCoupledLocalOperators
import FixedMass.PhysicalLocalComparisonGeometry

/-! A deterministic enlargement of the local gauge contains every
counted prefix cutoff and the newly inserted candidate. -/

open Function MeasureTheory Metric PAM4D Set
open scoped BigOperators FixedMass

namespace FixedMass
noncomputable section

open PhysicalCoupledLocationStage

theorem physicalCountedCoupled_cutoffs_of_gauge
    {n : ℕ} (q : Fin (n+1) → ScreeningRadius)
    {R Q B H D K : ℝ} (z : UnitTorus) (A : Set UnitTorus) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hWidth : (q (Fin.last n)).width = B*(q (Fin.last n)).radius)
    (hR : R ≤ Q*(q (Fin.last n)).radius)
    (hPrefix : (∑ i : Fin n, (q i.castSucc).inputReach) ≤ H*(q (Fin.last n)).radius)
    (hD₀ : Q+(6/5)*H+(5/2)*B ≤ D) (hD₁ : 2*B ≤ D)
    (G : LocalTransferGeometry (q (Fin.last n)).radius K)
    (hZero : ∀ x ∈ unitGaugeCube z (q (Fin.last n)).radius (Real.pi^2*D^2), G.χ x = 0 ∧ G.θ x = 0) :
    (∀ x ∈ closedBall z (2*(q (Fin.last n)).width), G.χ x = 0 ∧ G.θ x = 0) ∧
    ∀ (k₀ k₁ : Fin (n+1) → ℕ) (loc₀ : ∀ i, Fin (k₀ i) → UnitTorus) (loc₁ : ∀ i, Fin (k₁ i) → UnitTorus),
      let ss := physicalCountedCoupledPrefix k₀ k₁ q loc₀ loc₁ z A R
      let s := physicalCountedCoupledLast k₀ k₁ q loc₀ loc₁ z A R
      ∀ x, (G.χ x ≠ 0 ∨ G.θ x ≠ 0) →
        max (exteriorRadius ss R) (exteriorRadius ss R+max 0 (s.radius.width/2)+2*s.radius.width) < dist x z := by
  let r := (q (Fin.last n)).radius
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  have hContain : closedBall z (D*r) ⊆ unitGaugeCube z r (Real.pi^2*D^2) := by
    have h := closedBall_subset_unitGaugeCube z hr (mul_nonneg hD hr.le)
    have hEq : Real.pi^2*(D*r)^2/r^2 = Real.pi^2*D^2 := by
      field_simp [hr.ne']
      ring
    simpa only [hEq] using h
  constructor
  · intro x hx
    apply hZero x
    apply hContain
    exact closedBall_subset_closedBall (by
      rw [hWidth,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hD₁ hr.le) hx
  · intro k₀ k₁ loc₀ loc₁ ss s x hx
    have hSum : (ss.map fun p ↦ p.radius.inputReach).sum ≤ H*r := by
      rw [physicalCountedCoupledPrefix_inputReach_sum k₀ k₁ q loc₀ loc₁ z A R]
      exact hPrefix
    have hMax : max (exteriorRadius ss R) (exteriorRadius ss R+max 0 (s.radius.width/2)+2*s.radius.width) ≤ D*r :=
      (exteriorRadius_last_cutoff_le ss s hR hB hWidth hr.le hSum).trans
        (mul_le_mul_of_nonneg_right hD₀ hr.le)
    have hDist := cutoff_ne_zero_implies_dist_of_unitGaugeCube z hr hD G hZero x
    exact hMax.trans_lt (hx.elim hDist.1 hDist.2)

theorem physicalCoupled_profile_off_ball
    {r K a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (z : UnitTorus) (G : LocalTransferGeometry r K)
    (hG : G.region = unitGaugeCube z r a) (x : UnitTorus)
    (hx : r*Real.sqrt a/2 < dist x z) :
    G.d x = 0 := by
  apply G.d_off
  rw [hG]
  intro h
  exact (not_le_of_gt hx) (mem_closedBall.mp (unitGaugeCube_subset_closedBall z hr ha h))

end
end FixedMass
