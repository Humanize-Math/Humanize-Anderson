import FixedMass.PhysicalCoarseMeshRates

/-! Scale arithmetic for the diagonal error and summed strip variance
from the actual relative covariance estimate. -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

theorem coarse_coupling_sq_eq {L : ℝ} (hL : 0 < L) (g : ℝ) :
    (g*L^(-1/2 : ℝ))^2 = g^2*L^(-1 : ℝ) := by
  rw [mul_pow,← Real.rpow_mul_natCast hL.le]
  congr 2
  norm_num

theorem coarse_mesh_stripVariance_rate {L A S U V d : ℝ} (p : ℕ) (hL : 1 ≤ L)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hULe : U ≤ S*(1+Real.log L)*L^(-2 : ℝ)) (hVLe : V ≤ A*(1+Real.log L)^p*L^(-1 : ℝ))
    (hd : 0 ≤ d) (hdLe : d ≤ L^(-20 : ℝ)) :
    2*U*V+2*d^2 ≤ (2*S*A+2)*(1+Real.log L)^(p+1)*L^(-3 : ℝ) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLog := Real.log_nonneg hL
  have hPow₀ : 0 ≤ (1+Real.log L)^p := by positivity
  have hLaws : L^(-2 : ℝ)*L^(-1 : ℝ) = L^(-3 : ℝ) := by
    rw [← Real.rpow_add hL₀]
    congr 1
    norm_num
  have hFirst : 2*U*V ≤ 2*S*A*(1+Real.log L)^(p+1)*L^(-3 : ℝ) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hULe (by norm_num)) hVLe hV (by positivity)).trans_eq ?_
    rw [pow_succ,← hLaws]
    ring
  have hSecond : 2*d^2 ≤ 2*(1+Real.log L)^(p+1)*L^(-3 : ℝ) := by
    rw [mul_assoc (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (pow_le_pow_left₀ hd hdLe 2).trans ?_
    rw [← Real.rpow_mul_natCast hL₀.le]
    have hR : L^((-20 : ℝ)*(2 : ℕ)) ≤ L^(-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    exact hR.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_right hLog)))
  exact (add_le_add hFirst hSecond).trans_eq (by ring)

theorem tendsto_coarse_scaled_diagonal_error (A : ℝ) (p : ℕ) :
    Tendsto (fun L : ℝ ↦ L*(A*(1+Real.log L)^p*L^(-21 : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_coarse_logPower_mul_rpow p (show (1 : ℝ)/4 ≤ 20 by norm_num)).const_mul A
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hScale : L*L^(-21 : ℝ) = L^(-20 : ℝ) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL]
    congr 1
    norm_num
  rw [← hScale]
  ring

end FixedMass
