import FixedMass.RareHeatGradientBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The exact baseline free form bound, first for compact smooth tests. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

set_option maxHeartbeats 850000

private theorem exists_rareCompact_continuous_norm_bound {g : Coordinates 4 → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hC x hx).trans (le_max_left _ _)
  · have h₀ : g x = 0 := by by_contra hn; exact hx (subset_tsupport _ hn)
    simp [h₀]

def rareHeatTestQuadratic (k : RareWeakPDETest) (t : ℝ) : ℝ :=
  ∫ x,k.value x*rareScaledHeatFn t k.value x

theorem rareHeatTestQuadratic_eq_pairing (k : RareWeakPDETest) (t : ℝ) :
    rareHeatTestQuadratic k t = ⟪k.asLp,rareEuclideanHeatAtTime t k.asLp⟫_ℝ := by
  rw [rareHeatTestQuadratic,L2.inner_def]
  have hK : MemLp k.value 2 volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
  apply integral_congr_ae
  filter_upwards [hK.coeFn_toLp,rareEuclideanHeatAtTime_coe_of_toLp t k.value hK] with x hx hHx
  change k.value x*rareScaledHeatFn t k.value x = ⟪hK.toLp k.value x,rareEuclideanHeatAtTime t (hK.toLp k.value) x⟫_ℝ
  rw [hx,hHx]
  simp [mul_comm]

theorem hasDerivAt_rareHeatTestQuadratic (k : RareWeakPDETest) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (rareHeatTestQuadratic k) (-(∫ x,k.value x*rareScaledHeatFn t k.negativeLaplacian x)) t := by
  let F (s : ℝ) (x : Coordinates 4) := k.value x*rareScaledHeatFn s k.value x
  let D (s : ℝ) (x : Coordinates 4) := -(k.value x*rareScaledHeatFn s k.negativeLaplacian x)
  have hk := k.smooth.continuous
  have hLap := k.continuous_negativeLaplacian
  obtain ⟨C,_,hC⟩ := exists_rareCompact_continuous_norm_bound hLap k.hasCompactSupport_negativeLaplacian
  obtain ⟨B,_,hB⟩ := exists_rareCompact_continuous_norm_bound hk k.compact
  have hF (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    (hk.measurable.mul (rareScaledHeatFn_measurable s hk.measurable)).aestronglyMeasurable
  have hD (s : ℝ) : AEStronglyMeasurable (D s) volume :=
    ((hk.measurable.mul (rareScaledHeatFn_measurable s hLap.measurable)).neg).aestronglyMeasurable
  have hInt : Integrable k.value := hk.integrable_of_hasCompactSupport k.compact
  have hFt : Integrable (F t) := (hInt.norm.mul_const B).mono' (hF t) (.of_forall fun x => by
    change ‖k.value x*rareScaledHeatFn t k.value x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (rareScaledHeatFn_bound t k.value hB x) (norm_nonneg _))
  have hBound : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ∀ s ∈ ball t (t/2), ‖D s x‖ ≤ ‖k.value x‖*C :=
    .of_forall fun x s _ => by
      change ‖-(k.value x*rareScaledHeatFn s k.negativeLaplacian x)‖ ≤ _
      rw [norm_neg,norm_mul]
      exact mul_le_mul_of_nonneg_left (rareScaledHeatFn_bound s k.negativeLaplacian hC x) (norm_nonneg _)
  have hDeriv (x : Coordinates 4) (s : ℝ) (hs : s ∈ ball t (t/2)) :
      HasDerivAt (fun z => F z x) (D s x) s := by
    have hs₀ : 0 < s := by
      rw [mem_ball,Real.dist_eq,abs_lt] at hs
      linarith only [hs.1,ht]
    have h := (rareScaledHeatFn_hasDerivAt_test k hs₀ x).const_mul (k.value x)
    simpa only [F,D,mul_neg] using h
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := t) (F := F) (F' := D) (bound := fun x => ‖k.value x‖*C)
    (half_pos ht) (.of_forall hF) hFt (hD t) hBound (hInt.norm.mul_const C) (.of_forall hDeriv)).2
  simpa only [rareHeatTestQuadratic,D,F,integral_neg] using h

theorem rare_heat_defect_form_le_gradient_of_test (k : RareWeakPDETest) :
    ‖k.asLp‖^2-⟪k.asLp,rareEuclideanHeatAtTime 1 k.asLp⟫_ℝ ≤
      gradientEnergy4 (fun i => rareDirectionalDerivative (Pi.single i (1 : ℝ)) k.value) := by
  let E := gradientEnergy4 (fun i => rareDirectionalDerivative (Pi.single i (1 : ℝ)) k.value)
  let F := rareHeatTestQuadratic k
  let G (t : ℝ) := F t+E*t
  have hF₀ : F 0 = ‖k.asLp‖^2 := by
    simp [F,rareHeatTestQuadratic_eq_pairing,rareEuclideanHeatAtTime,real_inner_self_eq_norm_sq]
  have hAt₀ : ContinuousAt F 0 := by
    change Tendsto F (𝓝 0) (𝓝 (F 0))
    rw [hF₀,← real_inner_self_eq_norm_sq]
    have h : Tendsto (fun t => ⟪k.asLp,rareEuclideanHeatAtTime t k.asLp⟫_ℝ) (𝓝 0)
        (𝓝 ⟪k.asLp,k.asLp⟫_ℝ) := tendsto_const_nhds.inner (tendsto_rareEuclideanHeatAtTime_zero k.asLp)
    exact h.congr' (.of_forall fun t => (rareHeatTestQuadratic_eq_pairing k t).symm)
  have hDeriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt G (-(∫ x,k.value x*rareScaledHeatFn t k.negativeLaplacian x)+E) t := by
    simpa only [G,F,mul_one] using (hasDerivAt_rareHeatTestQuadratic k ht).add ((hasDerivAt_id t).const_mul E)
  have hCont : ContinuousOn G (Icc 0 1) := by
    intro t ht
    by_cases hz : t = 0
    · subst t
      exact (hAt₀.add (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
    · exact (hDeriv t (lt_of_le_of_ne ht.1 (Ne.symm hz))).continuousAt.continuousWithinAt
  have hInt : DifferentiableOn ℝ G (interior (Icc 0 1)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact (hDeriv t ht.1).differentiableAt.differentiableWithinAt
  have hMon : MonotoneOn G (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hCont hInt (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hDeriv t ht.1).deriv]
      have h := rare_heat_laplacian_form_le_gradient k ht.1
      change (∫ x,k.value x*rareScaledHeatFn t k.negativeLaplacian x) ≤ E at h
      linarith only [h])
  have h := hMon (show 0 ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    (show 1 ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) zero_le_one
  simp only [G,mul_zero,add_zero,mul_one,hF₀,F,rareHeatTestQuadratic_eq_pairing] at h
  rw [rareEuclideanHeatAtTime,dif_neg (lt_irrefl (0:ℝ)),ContinuousLinearMap.one_apply,
    real_inner_self_eq_norm_sq] at h
  change ‖k.asLp‖^2-⟪k.asLp,rareEuclideanHeatAtTime 1 k.asLp⟫_ℝ ≤ E
  linarith only [h]

end FixedMass
