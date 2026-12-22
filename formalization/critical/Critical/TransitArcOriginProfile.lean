import Critical.OriginSize
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Critical.Tangent.Origin

open Filter Topology
set_option maxHeartbeats 210000
variable {N r t σ δ : ℝ}

def driftScale (N σ : ℝ) := σ/root N^2

def driftRate (N σ r t : ℝ) :=
  driftScale N σ * (1/N + Real.exp (r-t))

def driftBound (N σ r t : ℝ) :=
  driftScale N σ * (t/N - Real.exp (r-t))

theorem drift_deriv (N σ r t : ℝ) :
    HasDerivAt (driftBound N σ r) (driftRate N σ r t) t := by
  have he := ((hasDerivAt_id' t).const_sub r).exp
  simpa only [driftBound,driftRate,neg_one_mul,mul_neg,mul_one,sub_neg_eq_add] using
    (((hasDerivAt_id' t).div_const N).sub he).const_mul (driftScale N σ)

theorem drift_price (hn : 1 ≤ N) (hx : 320 ≤ root N) (hs : 0 ≤ σ) (hd : δ < 1/200)
    (hr : -3*N ≤ r) (ht : t ≤ 0) :
    driftBound N σ r t - driftBound N σ r r + driftScale N σ ≤ N^(-(2*δ))*σ/64 := by
  have hp := zero_lt_one.trans_le hn
  have hk : 0 < root N := by linarith only [hx]
  have h₀ : (root N)⁻¹ ≤ N^(-(2*δ)) := by
    rw [root,← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])
  have h₁ : 0 ≤ driftScale N σ := div_nonneg hs (sq_nonneg _)
  have he : t/N - Real.exp (r-t) - (r/N - Real.exp (r-r)) + 1 ≤ 5 := by
    rw [sub_self,Real.exp_zero]
    linarith only [div_nonpos_of_nonpos_of_nonneg ht hp.le,
      (le_div_iff₀ hp).mpr hr,Real.exp_pos (r-t)]
  refine le_trans (b:=driftScale N σ * 5) ?_ ?_
  · unfold driftBound
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he h₁)
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hs)
    (by norm_num : (0:ℝ) ≤ 64))
  unfold driftScale
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hk 2)]
  rw [show (root N)⁻¹ * σ/64 * root N^2 = root N*σ/64 by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_right hx hs]

end Critical.Tangent.Origin
