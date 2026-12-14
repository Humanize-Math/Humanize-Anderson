import FixedMass.RareCenterSelection
import Mathlib.Tactic.Linarith

/-! Compatible local Hausdorff limits define a single closed set of
limiting active centers on the Euclidean chart. -/

open Filter Function Metric Set TopologicalSpace
open EMetric (hausdorffEdist hausdorffEdist_comm exists_edist_lt_of_hausdorffEdist_lt)
open scoped ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000

theorem tendsto_rareSelectedCenters_hausdorffEdist {X : Type*} [MetricSpace X]
    (A : ℕ → Set X) (L : Set X)
    (hA : ((∀ᶠ n in atTop, A n = ∅) ∧ L = ∅) ∨
      ∃ (B : ℕ → NonemptyCompacts X) (C : NonemptyCompacts X),
        (∀ᶠ n in atTop, (B n : Set X) = A n) ∧ (C : Set X) = L ∧
        Tendsto (fun n => hausdorffDist (B n : Set X) C) atTop (𝓝 0)) :
    Tendsto (fun n => hausdorffEdist (A n) L) atTop (𝓝 0) := by
  rcases hA with ⟨hA,hL⟩ | ⟨B,C,hB,hC,hDist⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hA] with n hn
    change (0 : ℝ≥0∞) = hausdorffEdist (A n) L
    simp [hn,hL]
  · have hLift :
        Tendsto (fun n => ENNReal.ofReal (hausdorffDist (B n : Set X) C)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hDist)
    refine hLift.congr' (hB.mono fun n hn => ?_)
    change ENNReal.ofReal (hausdorffDist (B n : Set X) C) = hausdorffEdist (A n) L
    rw [hausdorffDist,ENNReal.ofReal_toReal,hn,hC]
    exact hausdorffEdist_ne_top_of_nonempty_of_bounded (B n).nonempty C.nonempty
      (B n).isCompact.isBounded C.isCompact.isBounded

private theorem subset_of_hausdorffEdist_limits {X : Type*} [MetricSpace X]
    (A B : ℕ → Set X) (K M : Set X) (hM : IsClosed M)
    (hAK : Tendsto (fun n => hausdorffEdist (A n) K) atTop (𝓝 0))
    (hBM : Tendsto (fun n => hausdorffEdist (B n) M) atTop (𝓝 0))
    (hAB : ∀ᶠ n in atTop, A n ⊆ B n) : K ⊆ M := by
  intro x hx
  rw [← hM.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  let e := ENNReal.ofReal (ε/2)
  have he : 0 < e := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨n,⟨hA,hB⟩,hSub⟩ := (((hAK.eventually (Iio_mem_nhds he)).and
    (hBM.eventually (Iio_mem_nhds he))).and hAB).exists
  have hK : hausdorffEdist K (A n) < e := by
    rw [hausdorffEdist_comm]
    exact hA
  obtain ⟨y,hy,hxy⟩ := exists_edist_lt_of_hausdorffEdist_lt hx hK
  obtain ⟨z,hz,hyz⟩ := exists_edist_lt_of_hausdorffEdist_lt (hSub hy) hB
  refine ⟨z,hz,(dist_triangle x y z).trans_lt ?_⟩
  have h₁ : dist x y < ε/2 := edist_lt_ofReal.mp hxy
  have h₂ : dist y z < ε/2 := edist_lt_ofReal.mp hyz
  linarith only [h₁,h₂]

private theorem window_limit_ball_subset {X : Type*} [MetricSpace X]
    (A : ℕ → Set X) (c : X) (R S : ℝ) (K M : Set X) (hK : IsClosed K)
    (hAK : Tendsto (fun n => hausdorffEdist (A n ∩ closedBall c R) K) atTop (𝓝 0))
    (hBM : Tendsto (fun n => hausdorffEdist (A n ∩ closedBall c S) M) atTop (𝓝 0)) :
    M ∩ ball c R ⊆ K := by
  rintro x ⟨hx,hR⟩
  have hxR : dist x c < R := mem_ball.mp hR
  rw [← hK.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  let b := min (ε/2) ((R-dist x c)/2)
  have hb : 0 < b := lt_min (half_pos hε) (half_pos (sub_pos.mpr hxR))
  let e := ENNReal.ofReal b
  have he : 0 < e := ENNReal.ofReal_pos.mpr hb
  obtain ⟨n,hA,hB⟩ := ((hAK.eventually (Iio_mem_nhds he)).and
    (hBM.eventually (Iio_mem_nhds he))).exists
  have hM : hausdorffEdist M (A n ∩ closedBall c S) < e := by
    rw [hausdorffEdist_comm]
    exact hB
  obtain ⟨y,hy,hxy⟩ := exists_edist_lt_of_hausdorffEdist_lt hx hM
  have hxyR : dist x y < b := edist_lt_ofReal.mp hxy
  have hyR : y ∈ closedBall c R := by
    apply mem_closedBall.mpr
    have h := dist_triangle y x c
    rw [dist_comm y x] at h
    linarith only [h,hxR,hxyR,show b ≤ (R-dist x c)/2 from min_le_right _ _]
  obtain ⟨z,hz,hyz⟩ := exists_edist_lt_of_hausdorffEdist_lt (show y ∈ A n ∩ closedBall c R from
    ⟨hy.1,hyR⟩) hA
  refine ⟨z,hz,(dist_triangle x y z).trans_lt ?_⟩
  have hyzR : dist y z < b := edist_lt_ofReal.mp hyz
  linarith only [hxyR,hyzR,show b ≤ ε/2 from min_le_left _ _]

/-- Local limits from any increasing family of centered compact windows
agree on the interior of each smaller window. -/
theorem rareWindowLimits_compatible {X : Type*} [MetricSpace X]
    (A : ℕ → Set X) (c : X) (K : ℕ → Set X) (hK : ∀ R, IsClosed (K R))
    (hLim : ∀ R : ℕ, Tendsto (fun n => hausdorffEdist (A n ∩ closedBall c (R : ℝ)) (K R))
      atTop (𝓝 0)) :
    Monotone K ∧ IsClosed (⋃ R, K R) ∧
      ∀ R : ℕ, (⋃ S, K S) ∩ ball c (R : ℝ) = K R ∩ ball c (R : ℝ) := by
  have hMono (R S : ℕ) (hRS : R ≤ S) : K R ⊆ K S :=
    subset_of_hausdorffEdist_limits _ _ _ _ (hK S) (hLim R) (hLim S)
      (.of_forall fun _ x hx => ⟨hx.1,closedBall_subset_closedBall (by exact_mod_cast hRS) hx.2⟩)
  have hLocal (R : ℕ) : (⋃ S, K S) ∩ ball c (R : ℝ) = K R ∩ ball c (R : ℝ) := by
    ext x
    constructor
    · rintro ⟨hx,hR⟩
      obtain ⟨S,hS⟩ := mem_iUnion.mp hx
      exact ⟨window_limit_ball_subset A c R S (K R) (K S) (hK R) (hLim R) (hLim S) ⟨hS,hR⟩,hR⟩
    · rintro ⟨hx,hR⟩
      exact ⟨mem_iUnion.mpr ⟨R,hx⟩,hR⟩
  refine ⟨fun _ _ h => hMono _ _ h,isClosed_of_closure_subset ?_,hLocal⟩
  intro x hx
  obtain ⟨R,hR⟩ := exists_nat_gt (dist x c)
  suffices hxK : x ∈ closure (K R) by
    rw [(hK R).closure_eq] at hxK
    exact mem_iUnion.mpr ⟨R,hxK⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let b := min ε ((R : ℝ)-dist x c)
  have hb : 0 < b := lt_min hε (sub_pos.mpr hR)
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx b hb
  have hyR : y ∈ ball c (R : ℝ) := by
    apply mem_ball.mpr
    have h := dist_triangle y x c
    rw [dist_comm y x] at h
    linarith only [h,hxy,show b ≤ (R : ℝ)-dist x c from min_le_right _ _]
  have hy' : y ∈ K R ∩ ball c (R : ℝ) := hLocal R ▸ ⟨hy,hyR⟩
  exact ⟨y,hy'.1,hxy.trans_le (min_le_left _ _)⟩

end FixedMass
