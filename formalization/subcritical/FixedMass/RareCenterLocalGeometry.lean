import FixedMass.RareAddedPotentialLimit

/-! Compact truncation of the exact lifted screening regions. -/

open Metric PAM4D Set

noncomputable section
namespace FixedMass

theorem rareAddedRegion_inter_closedBall_iff {A : Set (Coordinates 4)} (hA : IsCompact A)
    {x : Coordinates 4} {R r P : ℝ} (hx : x ∈ closedBall 0 R) (hP : R+r ≤ P) :
    x ∈ rareAddedRegion (A ∩ closedBall 0 P) r ↔ x ∈ rareAddedRegion A r := by
  have hClosed : IsClosed (A ∩ closedBall 0 P) := hA.isClosed.inter isClosed_closedBall
  constructor
  · intro hm
    obtain ⟨y,hy,hNear⟩ := hClosed.exists_infDist_eq_dist hm.1 x
    exact ⟨⟨y,hy.1⟩,(infDist_le_dist_of_mem hy.1).trans (hNear ▸ hm.2)⟩
  · intro hm
    obtain ⟨y,hy,hNear⟩ := hA.isClosed.exists_infDist_eq_dist hm.1 x
    have hxy : dist x y ≤ r := hNear ▸ hm.2
    have hy' : y ∈ closedBall 0 P := by
      rw [mem_closedBall]
      calc
        dist y 0 ≤ dist y x+dist x 0 := dist_triangle _ _ _
        _ ≤ r+R := add_le_add (by rwa [dist_comm]) hx
        _ ≤ P := by rwa [add_comm]
    exact ⟨⟨y,hy,hy'⟩,(infDist_le_dist_of_mem (show y ∈ A ∩ closedBall 0 P from ⟨hy,hy'⟩)).trans hxy⟩

theorem rareAddedPotential_inter_closedBall_eq {A : Set (Coordinates 4)} (hA : IsCompact A)
    (η B : ℝ) {x : Coordinates 4} {R P : ℝ} (hx : x ∈ closedBall 0 R) (hP : R+2*B*η ≤ P) :
    rareAddedPotential (A ∩ closedBall 0 P) η B x = rareAddedPotential A η B x := by
  have h := rareAddedRegion_inter_closedBall_iff hA hx hP
  by_cases hm : x ∈ rareAddedRegion A (2*B*η)
  · rw [rareAddedPotential,indicator_of_mem (h.mpr hm),rareAddedPotential,indicator_of_mem hm]
  · rw [rareAddedPotential,indicator_of_not_mem (fun hh => hm (h.mp hh)),
      rareAddedPotential,indicator_of_not_mem hm]

theorem rareAddedPotential_eq_of_local_centers_agreement
    {A D : Set (Coordinates 4)} (hA : IsClosed A) (hD : IsClosed D)
    {c x : Coordinates 4} {R M η B : ℝ} (hx : x ∈ closedBall c R) (hM : R+2*B*η < M)
    (hAgree : ∀ y ∈ ball c M, y ∈ A ↔ y ∈ D) :
    rareAddedPotential A η B x = rareAddedPotential D η B x := by
  have hTransfer {S T : Set (Coordinates 4)} (hS : IsClosed S)
      (hST : ∀ y ∈ ball c M, y ∈ S → y ∈ T)
      (hm : x ∈ rareAddedRegion S (2*B*η)) : x ∈ rareAddedRegion T (2*B*η) := by
    obtain ⟨y,hy,hNear⟩ := hS.exists_infDist_eq_dist hm.1 x
    have hxy : dist x y ≤ 2*B*η := hNear ▸ hm.2
    have hyM : y ∈ ball c M := by
      apply mem_ball.mpr
      have h := dist_triangle y x c
      rw [dist_comm y x] at h
      linarith only [h,hxy,mem_closedBall.mp hx,hM]
    have hyT := hST y hyM hy
    exact ⟨⟨y,hyT⟩,(infDist_le_dist_of_mem hyT).trans hxy⟩
  have h : x ∈ rareAddedRegion A (2*B*η) ↔ x ∈ rareAddedRegion D (2*B*η) :=
    ⟨hTransfer hA (fun y hy => (hAgree y hy).1),hTransfer hD (fun y hy => (hAgree y hy).2)⟩
  by_cases hm : x ∈ rareAddedRegion A (2*B*η)
  · rw [rareAddedPotential,indicator_of_mem hm,rareAddedPotential,indicator_of_mem (h.mp hm)]
  · rw [rareAddedPotential,indicator_of_not_mem hm,rareAddedPotential,
      indicator_of_not_mem (fun h' => hm (h.mpr h'))]

end FixedMass
