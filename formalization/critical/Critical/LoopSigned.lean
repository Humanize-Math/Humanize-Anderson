import Critical.LoopVariation
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! A signed smooth dilation derivative is a scalar times the difference
of two smooth probability densities. Both have bounded support. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

theorem velocity_compact : HasCompactSupport (velocity m) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) m.radius) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (velocity_support m _ h))

private theorem normalize {R K : ℝ} (hR : 0 ≤ R) (hK : 0 < K) (f : X → ℝ)
    (hs : ContDiff ℝ ∞ f) (hn : ∀ x, 0 ≤ f x) (he : ∀ x, f (-x) = f x)
    (hr : ∀ x, R < ‖x‖ → f x = 0) (hi : ∫ x, f x = K) :
    ∃ a : UnitTorusMollifier, ∀ x, a.φ x = f x / K := by
  have hh : ContDiff ℝ ∞ (fun x => f x / K) := hs.div_const _
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:X) R).exists_bound_of_continuousOn
    hh.continuous.continuousOn
  refine ⟨⟨fun x => f x / K,R,|C|,hR,?_,?_,hh,?_,?_,?_⟩,fun _ => rfl⟩
  · intro x hx
    simp only [hr x hx,zero_div]
  · intro x
    by_cases h : R < ‖x‖
    · simp [hr x h]
    rw [← Real.norm_eq_abs]
    exact (hC x (by simpa [Metric.mem_closedBall] using le_of_not_gt h)).trans (le_abs_self C)
  · intro x
    simp only [he x]
  · exact fun x => div_nonneg (hn _) hK.le
  · rw [integral_div,hi,div_self hK.ne']

theorem signed :
    ∃ (a b : UnitTorusMollifier) (K : ℝ), 0 < K ∧
      ∀ x, velocity m x = K * (a.φ x - b.φ x) := by
  have hr := m.radius_nonneg
  let χ : ContDiffBump (0:X) := ⟨m.radius+1,m.radius+2,by positivity,by linarith⟩
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:X) m.radius).exists_bound_of_continuousOn
    (velocity_smooth m).continuous.continuousOn
  let f (x : X) := (|C|+1)*χ x
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul χ.contDiff
  have hn (x : X) : 0 ≤ f x := mul_nonneg (by positivity) χ.nonneg
  have he (x : X) : f (-x) = f x := by simp [f,χ.neg]
  have hs (x : X) (h : m.radius+2 < ‖x‖) : f x = 0 := by
    have hh : χ.rOut ≤ dist x 0 := by rw [dist_zero_right];exact h.le
    unfold f
    rw [χ.zero_of_le_dist hh,mul_zero]
  let K := ∫ x, f x
  have hK : 0 < K := by
    unfold K f
    rw [integral_const_mul]
    exact mul_pos (by positivity) χ.integral_pos
  have hb (x : X) : 0 ≤ velocity m x + f x := by
    by_cases h : m.radius < ‖x‖
    · simpa only [velocity_support m _ h,zero_add] using hn x
    have hh : x ∈ Metric.closedBall (0:X) m.radius :=
      by simpa [Metric.mem_closedBall] using le_of_not_gt h
    have hx : x ∈ Metric.closedBall (0:X) χ.rIn :=
      Metric.closedBall_subset_closedBall (show m.radius ≤ m.radius+1 by linarith) hh
    have ht := hC x hh
    rw [Real.norm_eq_abs] at ht
    unfold f
    rw [χ.one_of_mem_closedBall hx,mul_one]
    linarith only [ht,neg_le_abs (velocity m x),le_abs_self C]
  have hi : Integrable f := χ.integrable.const_mul _
  have hv : Integrable (velocity m) := (velocity_smooth m).continuous.integrable_of_hasCompactSupport (velocity_compact m)
  obtain ⟨a,ha⟩ := normalize (R := m.radius+2) (by positivity) hK (fun x => velocity m x + f x)
    ((velocity_smooth m).add hf) hb (fun x => by simp only [velocity_even m,he x])
    (fun x h => by simp only [velocity_support m x (by linarith only [h]),hs x h,add_zero])
    (by rw [integral_add hv hi,velocity_mass,zero_add])
  obtain ⟨b,hb'⟩ := normalize (R := m.radius+2) (by positivity) hK f hf hn he hs rfl
  refine ⟨a,b,K,hK,fun x => ?_⟩
  rw [ha,hb',← sub_div,add_sub_cancel_right,mul_div_cancel₀ _ hK.ne']

end Critical.TwoLoop.Return
