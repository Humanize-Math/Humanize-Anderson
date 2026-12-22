import Critical.Endpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform microscopic endpoint bounds for the clock

Only the logarithmic length of the initial interval enters the estimate
of U. The actual lower-endpoint expansion then makes the quadratic term
small and bounds the reciprocal denominator away from zero.
-/
noncomputable section
namespace Critical.TwoLoop.Endpoint
open Filter Topology

structure Micro (p : Endpoint) (K N δ : ℝ) : Prop where
  variance : p.q ≤ K/N
  time : p.run.time 0 + p.L ≤ K * Real.log N
  constant : |p.A| ≤ K
  upper : p.D ≤ K
  error : |p.e| ≤ K*N^(-δ)
  inv : 1/p.D ≤ K

namespace Micro

theorem log_bound {p : Endpoint} {K N δ : ℝ} (h : p.Micro K N δ)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hn : 1 ≤ N) (hl : 1 ≤ Real.log N) :
    1+|p.U| ≤ (K^2+3*K+1)*Real.log N := by
  have hk := zero_le_one.trans hK
  have ht : 0 ≤ p.run.time 0 + p.L := by linarith only [p.microscopic]
  have hu := mul_le_mul h.upper h.time ht hk
  have hv := mul_nonneg p.hD.le ht
  have he : |p.e| ≤ K :=
    h.error.trans (mul_le_of_le_one_right hk
      (Real.rpow_le_rpow_of_exponent_le hn (neg_nonpos.mpr hδ.le) |>.trans_eq (Real.rpow_zero N)))
  have hw : |p.U| ≤ K*(K*Real.log N)+3*K := by
    rw [p.hU,abs_le]
    constructor <;> linarith only [hu,hv,abs_le.mp h.constant,abs_le.mp he,h.upper,p.hD,hK]
  linarith only [hw,hl,mul_le_mul_of_nonneg_left hl hk]

private theorem quarter (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, C * Real.log N ≤ N^(1/4:ℝ) := by
  have ht := (isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (ge_mem_nhds zero_lt_one)]
    with N hn hh
  change C * (Real.log N / N^(1/4:ℝ)) ≤ 1 at hh
  rwa [← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hn _),one_mul] at hh

theorem bounds {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hu : δ ≤ 1/2) :
    ∀ᶠ N : ℝ in atTop, ∀ p : Endpoint, p.Micro K N δ →
      p.q*(1+p.U^2) ≤ K * N^(-δ) ∧ 1/2 ≤ 1+p.q*p.U := by
  have ht := (tendsto_rpow_neg_atTop hδ).const_mul K
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1),quarter (K^2+3*K+1),
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with N hn hl hh hs
  intro p h
  have hk := zero_lt_one.trans_le hK
  have hp := zero_lt_one.trans_le hn
  have hf := (h.log_bound hK hδ hn hl).trans hh
  have hw : 1+p.U^2 ≤ N^(1/2:ℝ) := by
    calc
      _ ≤ (1+|p.U|)^2 := by nlinarith only [sq_abs p.U,abs_nonneg p.U]
      _ ≤ (N^(1/4:ℝ))^2 := pow_le_pow_left₀ (by positivity) hf 2
      _ = _ := by rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have hb : p.q*(1+p.U^2) ≤ K*N^(-δ) := by
    refine (mul_le_mul h.variance hw (by positivity) (by positivity)).trans ?_
    rw [div_eq_mul_inv,mul_assoc,← Real.rpow_neg_one,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hu])) hk.le
  refine ⟨hb,?_⟩
  have hv : -p.U ≤ 1+p.U^2 := by nlinarith only [sq_nonneg (p.U+1/2)]
  linarith only [mul_le_mul_of_nonneg_left hv p.hq.le,hb,hs]

end Micro
end Critical.TwoLoop.Endpoint
