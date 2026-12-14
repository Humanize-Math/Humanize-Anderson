import FixedMass.RareOriginNoiseTestLimit
import Mathlib.Analysis.Calculus.MeanValue

/-! The origin probes have a uniform spatial increment bound when
their smoothing radii stay bounded away from zero. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem UnitTorusMollifier.exists_lipschitzWith (φ : UnitTorusMollifier) :
    ∃ C : ℝ≥0, LipschitzWith C φ.φ := by
  have hK : IsCompact (Metric.closedBall (0 : Coordinates 4) φ.radius) := isCompact_closedBall _ _
  have hDeriv := φ.smooth.continuous_fderiv (by simp)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hDeriv.continuousOn
  let C : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
  refine ⟨C,lipschitzWith_of_nnnorm_fderiv_le (φ.smooth.differentiable (by simp)) fun x => ?_⟩
  change ‖fderiv ℝ φ.φ x‖ ≤ max B 0
  by_cases hx : x ∈ Metric.closedBall (0 : Coordinates 4) φ.radius
  · exact (hB x hx).trans (le_max_left _ _)
  · have hOut : x ∉ tsupport φ.φ := by
      intro hx'
      apply hx
      refine (show tsupport φ.φ ⊆ Metric.closedBall (0 : Coordinates 4) φ.radius from ?_) hx'
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      rw [Metric.mem_closedBall,dist_zero_right]
      exact le_of_not_gt (fun h => hy (φ.support y h))
    have hZ : fderiv ℝ φ.φ x = 0 := by
      by_contra hn
      exact hOut (support_fderiv_subset (𝕜 := ℝ) hn)
    rw [hZ,norm_zero]
    exact le_max_right _ _

theorem exists_rareOriginNoiseTest_uniform_increment (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ} (hs : a ≤ s) (x y : Coordinates 4), dist x y ≤ 3*a →
      ‖rareOriginNoiseTest φ (ha.trans_le hs) x-rareOriginNoiseTest φ (ha.trans_le hs) y‖ ≤ C*dist x y := by
  obtain ⟨K,hK⟩ := φ.exists_lipschitzWith
  have hB : 0 ≤ φ.bound := (abs_nonneg _).trans (φ.bounded 0)
  let B := physicalNoiseScale φ.radius φ.bound (K : ℝ)
  have hB₀ : 0 < B := physicalNoiseScale_pos φ.radius_nonneg hB K.coe_nonneg
  refine ⟨B/(3*a^3),div_pos hB₀ (by positivity),?_⟩
  intro s hs x y hxy
  have hS : 0 < s := ha.trans_le hs
  have h := (physicalEuclideanNoiseTest_bounds hS φ.radius_nonneg hB K.coe_nonneg
    φ.smooth.continuous.measurable φ.support φ.bounded
    (fun z w => by simpa only [Real.dist_eq] using (lipschitzWith_iff_dist_le_mul.mp hK z w))).2
    x y (hxy.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  change (B/s^2)/(3*s) ≤ B/(3*a^3)
  rw [show (B/s^2)/(3*s) = B/(3*s^3) by
    field_simp [hS.ne']
    left
    ring]
  exact div_le_div_of_nonneg_left hB₀.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hs _) (by norm_num))

theorem continuous_rareMollifiedOriginProfile (φ : UnitTorusMollifier) {s : ℝ} (hs : 0 < s)
    (u : EuclideanRealL2) : Continuous (rareMollifiedOriginProfile φ s u) := by
  obtain ⟨C,hC,hInc⟩ := exists_rareOriginNoiseTest_uniform_increment φ hs
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := min (3*s) (ε/(C*‖u‖+1))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
  refine ⟨δ,hδ,fun {y} hy => ?_⟩
  have hy₀ : dist y x ≤ 3*s := hy.le.trans (min_le_left _ _)
  have hy' : dist y x < ε/(C*‖u‖+1) := hy.trans_le (min_le_right _ _)
  rw [← rareOriginNoiseTest_inner φ hs y u,← rareOriginNoiseTest_inner φ hs x u,
    Real.dist_eq,← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans_lt ?_
  have h := mul_le_mul_of_nonneg_right (hInc le_rfl y x hy₀) (norm_nonneg u)
  refine h.trans_lt ((show C*dist y x*‖u‖ ≤ dist y x*(C*‖u‖+1) by
    nlinarith only [(dist_nonneg : 0 ≤ dist y x)]).trans_lt
      ((lt_div_iff₀ (show 0 < C*‖u‖+1 by positivity)).mp hy'))

end FixedMass
