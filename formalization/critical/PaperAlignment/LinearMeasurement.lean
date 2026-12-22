import Critical.FastTableEndpoints
import Critical.AlarmBridgeTangents

/-! Linearized leading flow at arbitrary fixed measurement matrix.
The small power ε is allowed to be independent of the anchor precision. -/
noncomputable section
namespace Critical.LinearFlow
open MeasureTheory Set Filter Topology Secant Coordinates
open scoped NNReal Interval
set_option maxHeartbeats 420000
variable {N K W δ ξ ε : ℝ} {a m : Kinetic} {v : Fast} {g : Kinetic → Fast}

theorem AtAnchor.measured (h : AtAnchor (g a) v W K N (N^(-δ)))
    (hk : 0 < K) (hn : 1 ≤ N) (hd : 0 < δ) (hw : 0 ≤ W)
    (hs : 2*ξ+δ ≤ ε) (hr : ‖m-a‖ ≤ 2*N^(-ε))
    (hg : DifferentiableOn ℝ g (segment ℝ a m))
    (hf : ∀ z ∈ segment ℝ a m, ‖fderivWithin ℝ g (segment ℝ a m) z‖ ≤ K*N^(2*ξ)*W) :
    ‖g m - v‖ ≤ factor K*N^(-δ)*W := by
  have hp := zero_lt_one.trans_le hn
  have he := (convex_segment a m).norm_image_sub_le_of_norm_fderivWithin_le
    hg hf (left_mem_segment ℝ a m) (right_mem_segment ℝ a m)
  have hi := he.trans (anchor_product hn hs (by positivity) le_rfl hr)
  have h₀ := (Real.rpow_le_rpow_of_exponent_le hn (neg_nonpos.mpr hd.le)).trans_eq
    (Real.rpow_zero N)
  have hu := h.bound hk hp h₀ (Real.rpow_nonneg hp.le _) hw
  have ht := dist_triangle (g m) (g a) v
  simp only [dist_eq_norm] at ht
  unfold factor
  linarith only [ht,hi,hu]

theorem AtAnchor.coordstab {y : ℝ} {J : Kinetic}
    (h : AtAnchor (g a) (Secant.normalize N y J) W K N (N^(-δ)))
    (hk : 0 < K) (hn : 1 ≤ N) (hd : 0 < δ) (hw : 0 ≤ W)
    (hs : 2*ξ+δ ≤ ε) (hr : ‖m-a‖ ≤ 2*N^(-ε))
    (hg : DifferentiableOn ℝ g (segment ℝ a m))
    (hf : ∀ z ∈ segment ℝ a m, ‖fderivWithin ℝ g (segment ℝ a m) z‖ ≤ K*N^(2*ξ)*W) :
    ‖N⁻¹ • (g m).2-J‖ + N⁻¹*|(g m).1-y| ≤ 2*factor K*N^(-δ)*(W/N) := by
  have hp := zero_lt_one.trans_le hn
  have ht := h.measured hk hn hd hw hs hr hg hf
  simp only [Secant.normalize,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at ht
  have he : N⁻¹ • (g m).2 - J = N⁻¹ • ((g m).2 - N • J) := by
    rw [smul_sub,inv_smul_smul₀ hp.ne']
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add (max_le_iff.mp ht).2
    (max_le_iff.mp ht).1) (inv_pos.mpr hp).le).trans_eq (by field_simp; ring)

end Critical.LinearFlow
