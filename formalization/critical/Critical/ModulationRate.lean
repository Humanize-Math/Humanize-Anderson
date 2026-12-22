import Critical.BornRates

/-! Absorb the ninth power from the screened inverse and four
powers from the variance. The upper window controls fourteen powers. -/
noncomputable section
namespace Critical.Shield.Method.Charge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Outer Topology
open scoped FixedMass NNReal InnerProductSpace
set_option maxHeartbeats 260000
variable {β N K B L J D C R S A x g M δ : ℝ} {q : Plan β} {p : Record.Point N L}



theorem kinetic_power (hn : 1 ≤ N) (hg : 0 < g) (hq : g ≤ 64/N)
    (hx : 1 ≤ x) (hu : x^2 ≤ N^(1/8:ℝ)) :
    x^9*(g*x^2)^2 ≤ g*(64/N^(1/8:ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  have hs : x^13 ≤ N^(7/8:ℝ) := by
    refine (pow_le_pow_right₀ hx (by decide : (13:ℕ) ≤ 14)).trans ?_
    rw [show (14:ℕ) = 2*7 by decide,pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) hu 7).trans_eq ?_
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have he : g*x^13 ≤ 64/N^(1/8:ℝ) := by
    refine (mul_le_mul hq hs (pow_nonneg (zero_le_one.trans hx) _) (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity),mul_assoc,
      ← Real.rpow_add hp]
    norm_num
  exact (show x^9*(g*x^2)^2 = g*(g*x^13) by ring).trans_le (mul_le_mul_of_nonneg_left he hg.le)

theorem kinetic_rate (S : ℝ) :
    ∀ᶠ N in atTop, ∀ {g x K M δ : ℝ}, 0 < g → g ≤ 64/N → 1 ≤ x → x^2 ≤ N^(1/8:ℝ) →
      1 ≤ M → M ≤ N → 1 ≤ K → 0 < δ → δ ≤ 1/100 →
      S*(x^9*(g*x^2)^2) < g*(K*M^(-δ))/4096 := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_gt_atTop (4096*|S| * 64))]
    with N hn hh
  intro g x K M δ hg hq hx hu hm hm' hk hd hd'
  have hp := zero_lt_one.trans_le hn
  have he : |S| * (64/N^(1/8:ℝ)) < M^(-δ)/4096 := by
    calc
      _ = 4096*|S| * 64 / N^(1/8:ℝ) / 4096 := by ring
      _ < N^(1/16:ℝ) / N^(1/8:ℝ) / 4096 := by gcongr
      _ = N^(-(1/16:ℝ)) / 4096 := by rw [← Real.rpow_sub hp];norm_num
      _ ≤ N^(-δ)/4096 := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd'])) (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hm) hm' (neg_nonpos.mpr hd.le))
        (by norm_num)
  refine (mul_le_mul (le_abs_self S) (kinetic_power hn hg hq hx hu) (mul_nonneg (pow_nonneg (zero_le_one.trans hx) _) (sq_nonneg _)) (abs_nonneg _)).trans_lt ?_
  rw [mul_left_comm, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (he.trans_le (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) hk) (by norm_num))) hg

end Critical.Shield.Method.Charge
