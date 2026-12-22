import Critical.LoopReciprocal

/-! Uniform O(1/T) remainder on a finite time interval with no
dependence on its upper endpoint. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}

structure Profile (f : ℝ → ℝ) (K : ℝ) : Prop where
  positive : 0 ≤ K
  local_int : ∀ T > 0, IntervalIntegrable f volume 0 T
  fall : ∀ t ≥ 1, |f t - t⁻¹| ≤ K * (1/t^2)

namespace Profile
variable (h : Profile f K)
include h

theorem sub (ht : 1 ≤ T) (hu : T ≤ U) : IntervalIntegrable f volume T U := by
  have hh := zero_lt_one.trans_le ht
  apply (h.local_int _ (hh.trans_le hu)).mono_set
  rw [uIcc_of_le hu,uIcc_of_le (hh.le.trans hu)]
  exact Icc_subset_Icc hh.le le_rfl

theorem estimate (ht : 1 ≤ T) (hu : T ≤ U)
    (hi : IntervalIntegrable g volume T U)
    (he : ∀ t ∈ Icc T U, |g t| ≤ |f t - t⁻¹|) :
    |∫ t in T..U, g t| ≤ K/T := by
  have hp := zero_lt_one.trans_le ht
  have hj := (reciprocal hp hu).2.const_mul K
  refine (intervalIntegral.abs_integral_le_integral_abs hu).trans
    ((intervalIntegral.integral_mono_on hu hi.abs hj
      (fun t hz => (he t hz).trans (h.fall t (ht.trans hz.1)))).trans ?_)
  rw [intervalIntegral.integral_const_mul,integral_square hp hu,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (hp.le.trans hu))) h.positive

theorem second (ht : 1 ≤ T) :
    |(∫ t in T..2*T, f t * tilt T t) - (1-Real.log 2)| ≤ K/T := by
  have hp := zero_lt_one.trans_le ht
  have hu : T ≤ 2*T := by linarith
  have hi := (h.sub ht hu).mul_continuousOn (tilt_cont hp)
  have hj := (reciprocal hp hu).1.mul_continuousOn (tilt_cont hp)
  rw [← tilt_integral hp,← intervalIntegral.integral_sub hi hj]
  apply h.estimate ht hu (hi.sub hj)
  intro t hz
  obtain ⟨hl,hr⟩ := tilt_bounds hp hz
  rw [← sub_mul,abs_mul,abs_of_nonneg hl]
  exact mul_le_of_le_one_right (abs_nonneg _) hr

def mainPart (f : ℝ → ℝ) (T : ℝ) := (∫ t in (0:ℝ)..T, f t) - Real.log T

theorem difference (ht : 1 ≤ T) (hu : T ≤ U) :
    |mainPart f U - mainPart f T| ≤ K/T := by
  have hp := zero_lt_one.trans_le ht
  have hi := (reciprocal hp hu).1
  have hj := h.sub ht hu
  unfold mainPart
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.local_int T hp) hj,
    show ∀ a b c d : ℝ, a+b-c-(a-d) = b-(c-d) by intros;ring,
    ← Real.log_div (hp.trans_le hu).ne' hp.ne',← integral_inv_of_pos hp (hp.trans_le hu),
    ← intervalIntegral.integral_sub hj hi]
  exact h.estimate ht hu (hj.sub hi) fun _ _ => le_rfl

end Profile
end Critical.TwoLoop.Return
