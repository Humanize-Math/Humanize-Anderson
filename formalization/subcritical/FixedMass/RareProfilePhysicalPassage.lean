import FixedMass.RareProfilePairing
import FixedMass.RareTightFreeOperators

/-! The physical inner limit of the first potential term and its assembly
with the outer selected-profile limit. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem tendsto_rareIterated_of_two_limits {X : Type*} [MetricSpace X]
    {a : ℕ → ℕ → X} {b : ℕ → X} {c : X}
    (hInner : ∀ j, Tendsto (a j) atTop (𝓝 (b j)))
    (hOuter : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun p : ℕ × ℕ => a p.1 p.2) rareIteratedLimit (𝓝 c) := by
  refine rareIteratedLimit_tendsto_iff.2 fun ε hε => ?_
  filter_upwards [(Metric.tendsto_nhds.mp hOuter) (ε/2) (half_pos hε)] with j hj
  filter_upwards [(Metric.tendsto_nhds.mp (hInner j)) (ε/2) (half_pos hε)] with n hn
  have h := dist_triangle (a j n) (b j) c
  linarith only [hn,hj,h]

theorem tendsto_rarePhysicalProfilePairing_of_outer
    (L m : ℕ → ℝ) (s : ℕ → ℕ → ℝ)
    (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ j n, 0 < s j n)
    (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0))
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    (hs : ∀ j, Tendsto (s j) atTop (𝓝 ((η j)^2))) {α : ℝ} (hα : α < 1)
    (u : ℕ → EuclideanRealL2) (f : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2)
    (wL : ℕ → ℕ → EuclideanRealL2) (w : ℕ → EuclideanRealL2) (D : ℕ → ℝ)
    (hD : ∀ j, 0 ≤ D j) (hWBound : ∀ j, ∀ᶠ n in atTop, ‖wL j n‖ ≤ D j)
    (hW : ∀ j (q : EuclideanRealL2), Tendsto (fun n => ⟪q,wL j n⟫_ℝ) atTop (𝓝 ⟪q,w j⟫_ℝ))
    {a : ℝ} (hOuter : Tendsto (fun j => ⟪w j,rareEuclideanHeatAtTime ((1-α)*(η j)^2) f⟫_ℝ) atTop (𝓝 a)) :
    Tendsto (fun p : ℕ × ℕ => ⟪wL p.1 p.2, @rareCenteredRealize (L p.2) (hL₀ p.2)
      (@rareTorusCompensatedHeat (L p.2) (hL₀ p.2) α (m p.2) (s p.1 p.2) hα (hs₀ p.1 p.2)) (u p.2)⟫_ℝ)
      rareIteratedLimit (𝓝 a) := by
  let F (j n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusCompensatedHeat (L n) (hL₀ n) α (m n) (s j n) hα (hs₀ j n)) (u n)
  let A (j n : ℕ) := ⟪wL j n,F j n⟫_ℝ
  change Tendsto (fun p : ℕ × ℕ => A p.1 p.2) rareIteratedLimit (𝓝 a)
  refine tendsto_rareIterated_of_two_limits (a := A) ?_ hOuter
  intro j
  let t := (η j)^2
  have ht : 0 < t := sq_pos_of_pos (hη j)
  have ht' : 0 < (1-α)*t := mul_pos (sub_pos.mpr hα) ht
  have hStrong := tendsto_rareCenteredCompensatedHeat_of_tight_weak L m (s j) hL₀ (hs₀ j) ht hα
    hL hm (hs j) u f hB hU hWeak hTight
  have hStrong' : Tendsto (F j) atTop (𝓝 (rareEuclideanHeat ht' f)) := hStrong
  have hp := tendsto_inner_of_strong_left_weak_right (𝕜 := ℝ) (hD j) (hWBound j) hStrong' (hW j)
  rw [rareEuclideanHeatAtTime,dif_pos (show 0 < (1-α)*(η j)^2 from ht')]
  rw [real_inner_comm (rareEuclideanHeat ht' f) (w j)]
  exact hp.congr' (.of_forall fun n => real_inner_comm (wL j n) (F j n))

end FixedMass
