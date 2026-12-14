import FixedMass.RareMarkedGlobalCenters
import FixedMass.RareMarkedPhysicalMorreyNorm
import FixedMass.RareFiniteLocalCover

/-! The limiting screening potential inherits a global cell cover with
the same number of cells as the finite screening windows. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareMarkedLimitCellCoverUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_global_cell_cover_for_selected_added_potential
    {Ω : Type*} [MeasurableSpace Ω] {m B η₀ : ℝ}
    (hm : 0 < m) (hB : 0 < B) (hη₀ : 0 < η₀)
    (r η : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hη : ∀ n, 0 < η n)
    (hrLim : Tendsto r atTop (𝓝 0)) (hηLim : Tendsto η atTop (𝓝 η₀))
    (count : ℕ → ℕ) (U : ℕ → ScreeningPotentialSection Ω)
    (Qstep : ∀ n, Fin (count n+1) → ScreeningRadius)
    (sample : ∀ n, Ω × (Fin (count n+1) → UnitTorusCandidate))
    (hRadius : ∀ n, (Qstep n (Fin.last (count n))).radius = r n*η n)
    (hWidth : ∀ n, (Qstep n (Fin.last (count n))).width = B*(Qstep n (Fin.last (count n))).radius)
    (K : ℕ → Set (Coordinates 4)) (Z : Set (Coordinates 4)) (hZ : IsClosed Z)
    (hAgree : ∀ M : ℕ, Z ∩ ball 0 (M : ℝ) = K M ∩ ball 0 (M : ℝ))
    {N : ℕ} :
    let V (n : ℕ) (x : UnitTorus) := physicalScreeningLastJump m hm (U n) (Qstep n) (sample n) x
    let last (n : ℕ) := Qstep n (Fin.last (count n))
    let w (n : ℕ) := (screeningLastView (sample n)).2
    let energy (n : ℕ) := screeningEnergy m hm (last n)
      (physicalScreeningOnProduct m hm (U n) (Qstep n ∘ Fin.castSucc))
      (screeningLastView (sample n)).1
    let centers (n : ℕ) :=
      rareLiftedActiveCenters (last n).delta (fun z => ((w n).2 z).1) (fun z => ((w n).2 z).2)
        (energy n) (fun z => rareCandidateLift (r n) (((w n).2 z).1))
    (∀ M', 0 ≤ M' → ∀ᶠ n in atTop, ∃ E : Finset UnitTorus, E.card ≤ N ∧
      ∀ x ∈ closedBall (0:UnitTorus) (r n*M'), V n x ≠ 0 →
        ∃ z ∈ E, x ∈ closedBall z ((last n).radius/2)) →
    (∀ R : ℕ, ∀ᶠ n in atTop, w n ∉ hasLocalUncoveredCandidatePoint (last n) (0 : UnitTorus) (r n*(R:ℝ))) →
    (∀ M : ℕ, ((∀ᶠ n in atTop, centers n ∩ closedBall 0 (M : ℝ) = ∅) ∧ K M = ∅) ∨
      (∃ (C : ℕ → NonemptyCompacts (Coordinates 4)) (S : NonemptyCompacts (Coordinates 4)),
        (∀ᶠ n in atTop, (C n : Set (Coordinates 4)) = centers n ∩ closedBall 0 (M : ℝ)) ∧
        (S : Set (Coordinates 4)) = K M ∧
        Tendsto (fun n => hausdorffDist (C n : Set (Coordinates 4)) S) atTop (𝓝 0))) →
    ∃ c : Fin N → Coordinates 4, ∀ x, rareAddedPotential Z η₀ B x ≠ 0 →
      ∃ j, x ∈ closedBall (c j) ((4+2*B)*η₀) := by
  intro V last w energy centers hCover hNoHole hLim
  have hLocal (R : ℝ) (hR : 0 < R) : ∃ c : Fin N → Coordinates 4,
      ∀ x ∈ Z, dist x 0 ≤ R → ∃ j, dist x (c j) ≤ 2*η₀ := by
    obtain ⟨Y,hY⟩ := exists_nat_gt (R+1)
    obtain ⟨M,hM⟩ := exists_nat_gt ((Y:ℝ)+2*B*η₀)
    have hYM : (Y:ℝ) < M := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hM
    have hZY (x : Coordinates 4) (hx : x ∈ Z) (hX : dist x 0 ≤ R) : x ∈ K M := by
      have hxM : x ∈ ball (0:Coordinates 4) (M:ℝ) := mem_ball.mpr (by linarith only [hYM,hY,hX])
      have hp : x ∈ Z ∩ ball 0 (M:ℝ) := ⟨hx,hxM⟩
      rw [hAgree M] at hp
      exact hp.1
    rcases hLim M with ⟨_,hEmpty⟩ | ⟨C,S,hC,hS,hT⟩
    · refine ⟨fun _ => 0,fun x hx hX => ?_⟩
      have h := hZY x hx hX
      rw [hEmpty] at h
      exact (not_mem_empty x h).elim
    · let e := min 1 η₀
      have he : 0 < e := lt_min zero_lt_one hη₀
      have hWindow : Tendsto (fun n => (Y:ℝ)+2*B*η n) atTop (𝓝 ((Y:ℝ)+2*B*η₀)) :=
        (hηLim.const_mul (2*B)).const_add (Y:ℝ)
      have hInPotential : ∀ᶠ n in atTop, r n*((Y:ℝ)+2*B*η n) < 1/2 := by
        have h := hrLim.mul hWindow
        rw [zero_mul] at h
        exact h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
      have hInCover : ∀ᶠ n in atTop, r n*((Y:ℝ)+η₀) < 1/2 := by
        have h := hrLim.mul_const ((Y:ℝ)+η₀)
        rw [zero_mul] at h
        exact h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
      have hScale := hηLim.eventually (Iio_mem_nhds (by linarith only [hη₀] : η₀ < 2*η₀))
      have hData : ∀ᶠ n : ℕ in atTop, ∃ c : Fin N → Coordinates 4,
          ∀ x ∈ Z, dist x 0 ≤ R → ∃ j, dist x (c j) ≤ 2*η₀ := by
        filter_upwards [hC,hT.eventually (Iio_mem_nhds he),hNoHole Y,hInPotential,
          hWindow.eventually_le_const hM,hInCover,hScale,hCover (Y:ℝ) (Nat.cast_nonneg Y)]
          with n hn hDist hGood hInP hSize hInC hEta hTor
        obtain ⟨E,hE,hECover⟩ := hTor
        have hECover' (x : UnitTorus) (hx : x ∈ closedBall 0 (r n*(Y:ℝ))) (hv : V n x ≠ 0) :
            ∃ z ∈ E, x ∈ closedBall z (r n*(η n/2)) := by
          obtain ⟨z,hz,hNear⟩ := hECover x hx hv
          exact ⟨z,hz,by simpa only [last,hRadius n,mul_div_assoc] using hNear⟩
        obtain ⟨c,hc⟩ := exists_rarePhysicalChart_cellCover_of_torus (hr n)
          ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by simpa only [mul_comm] using hEta.le))
          hInC (V n) E hE hECover'
        refine ⟨c,fun x hx hX => ?_⟩
        have hxS : x ∈ S := by
          change x ∈ (S : Set (Coordinates 4))
          rw [hS]
          exact hZY x hx hX
        obtain ⟨z,hz,hzx⟩ := exists_dist_lt_of_hausdorffDist_lt' hxS hDist
          (hausdorffEdist_ne_top_of_nonempty_of_bounded (C n).nonempty S.nonempty
            (C n).isCompact.isBounded S.isCompact.isBounded)
        rw [hn] at hz
        have hzY : z ∈ closedBall (0 : Coordinates 4) (Y:ℝ) := by
          apply mem_closedBall.mpr
          have hTri := dist_triangle z x (0 : Coordinates 4)
          linarith only [hTri,hzx,hX,hY,show e ≤ 1 from min_le_left _ _]
        have hId := rarePhysicalAddedCoefficient_eq_window_of_no_hole (last n) (w n) (hr n) (hη n)
          ((hWidth n).trans (congrArg (B*·) (hRadius n))) (last n).delta (energy n)
          hGood hInP hSize z hzY
        have hId' := rarePhysicalAddedCoefficient_eq_lastJump hm (U n) (Qstep n) (sample n)
          (hRadius n) (hWidth n) z
        have hSupport : z ∈ rareAddedRegion (centers n ∩ closedBall 0 (M : ℝ)) (2*B*η n) :=
          ⟨⟨z,hz⟩,(infDist_zero_of_mem hz).le.trans
            (mul_nonneg (mul_nonneg (by norm_num) hB.le) (hη n).le)⟩
        have hzV : (r n)^2*V n (torusProjection4 1 (r n • z)) ≠ 0 := by
          rw [← hId',hId,rareAddedPotential,indicator_of_mem hSupport]
          exact mul_ne_zero (by norm_num) (pow_ne_zero _ (inv_ne_zero (hη n).ne'))
        obtain ⟨i,hi⟩ := hc z hzY hzV
        refine ⟨i,(dist_triangle x z (c i)).trans ?_⟩
        rw [dist_comm x z]
        exact (add_le_add (hzx.le.trans (min_le_right _ _)) (mem_closedBall.mp hi)).trans_eq (by ring)
      exact hData.exists.choose_spec
  obtain ⟨c,hc⟩ := exists_global_finite_cover_of_uniform_local_covers (0 : Coordinates 4)
    (show 0 ≤ 2*η₀ by positivity) N hLocal
  refine ⟨c,fun x hx => ?_⟩
  have hxRegion : x ∈ rareAddedRegion Z (2*B*η₀) := by
    apply of_not_not
    intro hAbsent
    exact hx (indicator_of_not_mem hAbsent _)
  obtain ⟨v,hv,hDist⟩ := hZ.exists_infDist_eq_dist hxRegion.1 x
  have hxv : dist x v ≤ 2*B*η₀ := hDist ▸ hxRegion.2
  obtain ⟨j,hj⟩ := hc v hv
  exact ⟨j,mem_closedBall.mpr ((dist_triangle x v (c j)).trans
    ((add_le_add hxv hj).trans_eq (by ring)))⟩

end FixedMass
