import Critical.Endpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Allocating the two smooth errors of the clock

Each integrand receives half the allowed error per unit of log radius.
The excess powers of N are 1 − δ and 1/4 − δ, respectively.
-/
noncomputable section
namespace Critical.TwoLoop.Run
open Filter Topology

private theorem saving (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℝ in atTop, C * N^(-a) ≤ 1 := by
  have ht := (tendsto_rpow_neg_atTop ha).const_mul C
  rw [mul_zero] at ht
  exact ht.eventually (ge_mem_nhds zero_lt_one)

theorem eventual_powers {K δ : ℝ} (hK : 1 ≤ K) (hδ : δ < 1/4) :
    ∀ᶠ N : ℝ in atTop, 3*(K*(K/N))^2 ≤ K*N^(-δ)/N/2 ∧
      K*(K/N)^(5/4:ℝ) ≤ K*N^(-δ)/N/2 := by
  have hk := zero_lt_one.trans_le hK
  filter_upwards [eventually_gt_atTop (0:ℝ),
    saving (6*K^3) (by linarith only [hδ] : 0 < 1-δ),
    saving (2*K^(5/4:ℝ)) (sub_pos.mpr hδ)] with N hn h₁ h₂
  have hp : 0 ≤ K*N^(-δ)/N/2 := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right hp h₁)
    rw [show -(1-δ) = δ-1 by ring,Real.rpow_sub hn,Real.rpow_one,Real.rpow_neg hn.le]
    have h := Real.rpow_pos_of_pos hn δ
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right hp h₂)
    rw [Real.div_rpow hk.le hn.le,show -(1/4-δ) = δ-1/4 by ring,
      Real.rpow_sub hn,Real.rpow_neg hn.le,
      show N^(5/4:ℝ) = N*N^(1/4:ℝ) by
        rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add hn,Real.rpow_one]]
    have h := Real.rpow_pos_of_pos hn δ
    have h' := Real.rpow_pos_of_pos hn (1/4:ℝ)
    field_simp
    ring

end Critical.TwoLoop.Run
