import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
set_option maxHeartbeats 420000

open Real

theorem separation_rate {N C γ M R b : ℝ} (hN : 2 ≤ N) (hc : C ≤ N)
    (hγ : 0 < γ) (hM : 101 ≤ γ*M) (hb : 0 < b) (hR : M*Real.log N*b ≤ R) :
    C*Real.exp (-(γ*(R/b))) ≤ 1/N^100 := by
  have hn : 1 ≤ N := by linarith
  have hn' := zero_lt_one.trans_le hn
  have h : 101*Real.log N ≤ γ*(R/b) := by
    refine (mul_le_mul_of_nonneg_right hM (Real.log_nonneg hn)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mpr hR) hγ.le
  calc
    _ ≤ N*Real.exp (-(101*Real.log N)) :=
      mul_le_mul hc (Real.exp_le_exp.mpr (neg_le_neg h)) (Real.exp_pos _).le hn'.le
    _ = _ := by
      rw [Real.exp_neg,show (101:ℝ) = ((101:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hn']
      field_simp
      ring

end Critical.Shield.Method.Vary.Gauge.Room
