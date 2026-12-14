import FixedMass.PhysicalRoughWindowGeometry
import FixedMass.RareAddedChartGeometry

/-! Assignment of separated cells in a fixed rare-coordinate window to
actual periodic cells on which the physical rough supremum is taken. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def rareRoughCellProjection (r : ℝ) (z : UnitTorus) (x : Coordinates 4) : UnitTorus :=
  z+torusProjection4 1 (r • x)

theorem dist_rareRoughCellProjection_le {r : ℝ} (hr : 0 ≤ r) (z : UnitTorus) (x y : Coordinates 4) :
    dist (rareRoughCellProjection r z x) (rareRoughCellProjection r z y) ≤ r*dist x y := by
  unfold rareRoughCellProjection
  rw [dist_add_left,dist_eq_norm x y]
  refine (unitTorusProjection_dist_le_inf_norm (r • x) (r • y)).trans_eq ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hr]

theorem rareRoughCellProjection_dist_le_iff {r d : ℝ} (hr : 0 < r)
    (z c : UnitTorus) (x : Coordinates 4) (hInside : r*(‖x‖+d) < 1/2) :
    dist (rareRoughCellProjection r z x) c ≤ r*d ↔ dist x (rareCandidateLift r (c-z)) ≤ d := by
  have h := rareCandidateLift_dist_le_iff hr x (c-z) hInside
  have he : dist (rareRoughCellProjection r z x) c = dist (torusProjection4 1 (r • x)) (c-z) := by
    unfold rareRoughCellProjection
    rw [← dist_sub_right _ _ z,add_comm z,add_sub_cancel_right]
  rwa [he]

set_option maxHeartbeats 1300000 in
theorem exists_rareRoughCell_pick {I : Type*} (x : I → Coordinates 4)
    {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hx : ∀ i, ‖x i‖ ≤ M)
    (hSep : Pairwise fun i j => 2*η ≤ dist (x i) (x j))
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (r ρ : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hρ : ∀ n, 0 < ρ n)
    (hGrid : ∀ n, 1/(N n:ℝ) ≤ ρ n)
    (hr₀ : Tendsto r atTop (𝓝 0)) (hRel : Tendsto (fun n => ρ n/r n) atTop (𝓝 η))
    (z : ℕ → UnitTorus) :
    ∃ pick : ∀ n, I → Fin 4 → Fin (N n), ∀ᶠ n in atTop,
      Injective (pick n) ∧ (∀ i, pick n i ∈ physicalRoughWindowCells (N n) (z n) (r n) (ρ n) M) ∧
        ∀ i y, y ∈ Metric.closedBall (x i) η →
          rareRoughCellProjection (r n) (z n) y ∈
            Metric.closedBall (unitCoarseGridCentre (N n) (pick n i)) (2*ρ n) := by
  classical
  have hZero (n : ℕ) : rareRoughCellProjection (r n) (z n) 0 = z n := by
    rw [rareRoughCellProjection,smul_zero]
    have h : torusProjection4 1 0 = 0 := by ext k; simp [torusProjection4]
    rw [h,add_zero]
  have hCover (n : ℕ) (i : I) := physicalRoughWindowCells_cover (hN n) (z n) (r n) (ρ n) M (hGrid n)
    (rareRoughCellProjection (r n) (z n) (x i))
    (Metric.mem_closedBall.2 (by
      have h := dist_rareRoughCellProjection_le (hr n).le (z n) (x i) 0
      rw [hZero,dist_zero_right] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hx i) (hr n).le)))
  choose pick hMem hCover' using hCover
  refine ⟨pick,?_⟩
  have hNear (n : ℕ) (i : I) :
      dist (rareRoughCellProjection (r n) (z n) (x i)) (unitCoarseGridCentre (N n) (pick n i)) ≤ ρ n/2 :=
    (Metric.mem_closedBall.1 (unitCoarseGridSource_subset_ball (hN n) (pick n i) (hCover' n i))).trans
      (div_le_div_of_nonneg_right (hGrid n) (by norm_num))
  have hLo : ∀ᶠ n in atTop, 3*η/4 < ρ n/r n :=
    hRel.eventually (Ioi_mem_nhds (show 3*η/4 < η by linarith only [hη]))
  have hHi : ∀ᶠ n in atTop, ρ n/r n < 2*η :=
    hRel.eventually (Iio_mem_nhds (show η < 2*η by linarith only [hη]))
  have hSmall : ∀ᶠ n in atTop, r n*(M+η) < 1/2 := by
    have h := hr₀.mul_const (M+η)
    rw [zero_mul] at h
    exact h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hLo,hHi,hSmall] with n hnLo hnHi hnSmall
  let d := (ρ n/r n)/2
  have hd : r n*d = ρ n/2 := by
    dsimp only [d]
    field_simp [(hr n).ne'] <;> ring
  have hInside (i : I) : r n*(‖x i‖+d) < 1/2 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add (hx i) ?_) (hr n).le) hnSmall
    dsimp only [d]
    linarith only [hnHi]
  have hLift (i : I) :
      dist (x i) (rareCandidateLift (r n) (unitCoarseGridCentre (N n) (pick n i)-z n)) ≤ d :=
    (rareRoughCellProjection_dist_le_iff (hr n) (z n) _ (x i) (hInside i)).1 (hd.symm ▸ hNear n i)
  refine ⟨?_,hMem n,?_⟩
  · intro i j hij
    apply Classical.byContradiction
    intro hne
    have hLow := hSep hne
    have h := hLift j
    rw [← hij,dist_comm] at h
    have hDist := (dist_triangle (x i) _ (x j)).trans (add_le_add (hLift i) h)
    dsimp only [d] at hDist
    linarith only [hDist,hLow,hnHi]
  · intro i y hy
    refine Metric.mem_closedBall.2 ((dist_triangle _ (rareRoughCellProjection (r n) (z n) (x i)) _).trans ?_)
    have h := (dist_rareRoughCellProjection_le (hr n).le (z n) y (x i)).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hy) (hr n).le)
    have hη' : 3*η/4*r n < ρ n := (lt_div_iff₀ (hr n)).1 hnLo
    linarith only [add_le_add h (hNear n i),hη',(hρ n).le]

end FixedMass
