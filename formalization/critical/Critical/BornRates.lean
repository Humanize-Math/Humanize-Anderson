import Critical.BornCollected

/-! Scale separation in the initial interval. Here x is the fourth
power of the ratio of the two radii and g is the bare variance. -/
noncomputable section
namespace Critical.Shield.Method.Charge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Outer Topology
open scoped FixedMass NNReal InnerProductSpace
set_option maxHeartbeats 260000
variable {β N K B L J D C R S A x g M δ : ℝ} {q : Plan β} {p : Record.Point N L}


theorem powers (hn : 1 ≤ N) (hg : 0 < g) (hq : g ≤ 64/N)
    (hx : 1 ≤ x) (hu : x ≤ N^(1/8:ℝ)) :
    g*x ≤ 64/N^(1/2:ℝ) ∧ (g*x)^2 ≤ g*(64/N^(1/2:ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  have hs : x^2 ≤ N^(1/2:ℝ) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hx) hu 2).trans ?_
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have he : g*x^2 ≤ 64/N^(1/2:ℝ) := by
    refine (mul_le_mul hq hs (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity),mul_assoc,
      ← Real.rpow_add hp]
    norm_num
  refine ⟨(mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide : (2:ℕ) ≠ 0)) hg.le).trans he,?_⟩
  rw [mul_pow,sq g,mul_assoc]
  exact mul_le_mul_of_nonneg_left he hg.le

theorem clip_rate (C D : ℝ) :
    ∀ᶠ N in atTop, ∀ {g x : ℝ}, 0 < g → g ≤ 64/N → 1 ≤ x → x ≤ N^(1/8:ℝ) →
      g*x ≤ 1 ∧ 2*(C*(D*(g*x)^6)) ≤ (g*x)^4/2 := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*|C*D| * 64^2),
    ht.eventually (eventually_ge_atTop 64)] with N hn hc hh
  intro g x hg hq hx hu
  have hp := zero_lt_one.trans_le hn
  have hl := (powers hn hg hq hx hu).1
  have he : (g*x)^2 ≤ 64^2/N := by
    refine (pow_le_pow_left₀ (mul_nonneg hg.le (zero_le_one.trans hx)) hl 2).trans_eq ?_
    rw [div_pow,← Real.rpow_mul_natCast hp.le]
    norm_num
  have h₀ : 4*(C*D)*(g*x)^2 ≤ 1 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self (C*D)) (by norm_num : (0:ℝ) ≤ 4))
      he (sq_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
    exact hc
  refine ⟨hl.trans ((div_le_iff₀ (by positivity)).mpr (by simpa using hh)),?_⟩
  linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (g*x)^4 by positivity)]

theorem mean_rate (S : ℝ) :
    ∀ᶠ N in atTop, ∀ {g x K M δ : ℝ}, 0 < g → g ≤ 64/N → 1 ≤ x → x ≤ N^(1/8:ℝ) →
      1 ≤ M → M ≤ N → 1 ≤ K → 0 < δ → δ ≤ 1/100 →
      S*(g*x)^2 < g*(K*M^(-δ))/6144 := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_gt_atTop (6144*|S| * 64))]
    with N hn hh
  intro g x K M δ hg hq hx hu hm hm' hk hd hd'
  have hp := zero_lt_one.trans_le hn
  have he : |S| * (64/N^(1/2:ℝ)) < M^(-δ)/6144 := by
    calc
      _ = 6144*|S| * 64 / N^(1/2:ℝ) / 6144 := by ring
      _ < N^(1/4:ℝ) / N^(1/2:ℝ) / 6144 := by gcongr
      _ = N^(-(1/4:ℝ)) / 6144 := by rw [← Real.rpow_sub hp];norm_num
      _ ≤ N^(-δ)/6144 := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd'])) (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hm) hm' (neg_nonpos.mpr hd.le))
        (by norm_num)
  refine (mul_le_mul (le_abs_self S) (powers hn hg hq hx hu).2 (sq_nonneg _) (abs_nonneg _)).trans_lt ?_
  rw [mul_left_comm, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (he.trans_le (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) hk) (by norm_num))) hg

end Critical.Shield.Method.Charge
