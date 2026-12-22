import Critical.AnnulusFreeGradientDegree
import Critical.AnnulusFreeGradientBudget

/-! Scale bookkeeping for the comparison of two derivatives. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open Real Filter Board Tangent.FreeSum
set_option maxHeartbeats 1500000

variable {A M N χ κ γ r ξ K : ℝ}

theorem order_power (ha : 0 ≤ A) (θ : ℝ) (n : ℕ) :
    gradientSize A θ = gradientSize (A^θ) 1 ∧
    probeMoment A θ n = probeMoment (A^θ) 1 n := by
  unfold gradientSize localCap probeMoment gradientPower
  constructor <;> rw [← Real.rpow_mul ha] <;> congr 1 <;> ring

def cutoffGap (κ K A M : ℝ) := min M (64*(K+2)*A/κ)

def farCost (κ K A M : ℝ) := Real.exp (κ/64*cutoffGap κ K A M/12)

def finalFee (κ K A M χ g : ℝ) := g*A^χ*Real.exp (-(κ/64*M)) + Real.exp (-K*A)

structure RangeReady (κ K χ A N : ℝ) : Prop where
  amount : 5 ≤ N
  small : N ≤ A
  order : 5*N^15 ≤ A^χ
  raw : 5*N^3 ≤ A
  long : N ≤ Real.exp ((K+2)*A/12)

theorem time_range {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1/64) (hc : 16*θ ≤ χ)
    (hk : 0 ≤ K) (κ : ℝ) :
    ∀ᶠ A in atTop, RangeReady κ K χ A (A^θ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 5)]
    with A ha h
  have hh := zero_lt_one.trans_le ha
  have h₀ : A^θ ≤ A := (Real.rpow_le_rpow_of_exponent_le ha (by linarith only [hu] : θ ≤ 1)).trans_eq (Real.rpow_one _)
  refine ⟨h,h₀,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (A^θ)^15)).trans ?_
    rw [← pow_succ',← Real.rpow_mul_natCast hh.le]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num;linarith only [hc])
  · refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (A^θ)^3)).trans ?_
    rw [← pow_succ',← Real.rpow_mul_natCast hh.le]
    exact (Real.rpow_le_rpow_of_exponent_le ha (by norm_num;linarith only [hu] : θ*((↑(3+1:ℕ)):ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  · rw [← Real.log_le_iff_le_exp (by positivity : 0 < A^θ),Real.log_rpow hh]
    have hl := Real.log_le_sub_one_of_pos hh
    linarith only [mul_le_mul_of_nonneg_left hl ht.le,mul_le_mul_of_nonneg_right hu hh.le,
      mul_nonneg hk hh.le,hh,ht]

variable {g : ℝ}

theorem RangeReady.short (ht : RangeReady κ K χ A N) (hg : 0 ≤ g) (hk : 0 < κ)
    (h : farCost κ K A M < N) :
    g*(gradientSize N 1)^3 + g*(gradientSize N 1)^3 ≤ finalFee κ K A M χ g := by
  have hn : 1 ≤ N := by linarith only [ht.amount]
  have hN := zero_lt_one.trans_le hn
  have hd : gradientSize N 1 ≤ N := (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/8/512 ≤ 1)).trans_eq (Real.rpow_one _)
  have he : cutoffGap κ K A M = M := by
    refine min_eq_left (le_of_not_ge ?_)
    intro hu
    rw [farCost,cutoffGap,min_eq_right hu,
      show κ/64*(64*(K+2)*A/κ)/12 = (K+2)*A/12 by field_simp;ring] at h
    exact (not_le_of_gt h) ht.long
  have h₁ := pow_le_pow_left₀ (show 0 ≤ farCost κ K A M from (Real.exp_pos _).le) h.le 12
  rw [farCost,he,← Real.exp_nat_mul,show (↑(12:ℕ):ℝ)*(κ/64*M/12) = κ/64*M by norm_num;ring] at h₁
  refine le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  have h₂ : 0 ≤ gradientSize N 1 := Real.rpow_nonneg hN.le _
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hd 3) hg
  refine (mul_le_mul (add_le_add h₃ h₃) h₁ (Real.exp_pos _).le (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.order hg)
  linarith only [show 0 ≤ g*N^15 by positivity]

theorem RangeReady.long_fee (ht : RangeReady κ K χ A N) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hk : 0 < κ) (hm : 0 ≤ M) :
    5*(1/(farCost κ K A M)^12)*(g*(gradientSize N 1)^3) ≤ finalFee κ K A M χ g := by
  have hn : 1 ≤ N := by linarith only [ht.amount]
  have hN := zero_lt_one.trans_le hn
  have ha := hN.trans_le ht.small
  have hd : gradientSize N 1 ≤ N := (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/8/512 ≤ 1)).trans_eq (Real.rpow_one _)
  have h₂ : 0 ≤ gradientSize N 1 := Real.rpow_nonneg hN.le _
  rw [farCost,← Real.exp_nat_mul,show (↑(12:ℕ):ℝ)*(κ/64*cutoffGap κ K A M/12) =
      κ/64*cutoffGap κ K A M by norm_num;ring,one_div,← Real.exp_neg]
  refine le_trans (le_of_eq (show 5*Real.exp (-(κ/64*cutoffGap κ K A M))*(g*(gradientSize N 1)^3) =
    (g*(5*(gradientSize N 1)^3))*Real.exp (-(κ/64*cutoffGap κ K A M)) by ring)) ?_
  by_cases hu : M ≤ 64*(K+2)*A/κ
  · rw [cutoffGap,min_eq_left hu]
    refine le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h₂ hd 3).trans
        (pow_le_pow_right₀ hn (by decide : 3 ≤ 15))) (by norm_num : (0:ℝ) ≤ 5)).trans ht.order)
      hg) (Real.exp_pos _).le
  rw [cutoffGap,min_eq_right (le_of_not_ge hu),
    show κ/64*(64*(K+2)*A/κ) = (K+2)*A by field_simp;ring]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have h₃ := (mul_le_of_le_one_left (by positivity : 0 ≤ 5*(gradientSize N 1)^3) hg').trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hd 3) (by norm_num)).trans ht.raw)
  refine (mul_le_mul_of_nonneg_right (h₃.trans
    (by linarith only [Real.add_one_le_exp A] : A ≤ Real.exp A)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [ha]

end Critical.Shield.Method.Vary.Gauge.Room

