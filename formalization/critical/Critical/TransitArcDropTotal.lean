import Critical.TransitArcDropRates
import Critical.FastGrowthTable

noncomputable section
namespace Critical.Shield.Method.Vary.GridDrop
open Filter Topology MeasureTheory ProbabilityTheory Alarm.Mass
open LinearFlow.Meter.Trace.Growth Seed
set_option maxHeartbeats 240000

variable {β N M δ K B : ℝ} {n : ℕ}

def Total (β C M : ℝ) : Prop :=
  ∀ n : ℕ, (n:ℝ) ≤ C*M → n*(6*envelope β M*jump β M+3*(jump β M)^2) ≤ 1/M^2

theorem totals (hb : 0 < β) (C : ℝ) : ∀ᶠ M in atTop, Total β C M := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(3:ℕ) : ℝ) (β/32)
    (by positivity)).const_mul (9*|C|)
  rw [mul_zero] at ht
  have hg : ∀ᶠ M : ℝ in atTop, 9*|C| * (M^3*Real.exp (-(β/32)*M)) ≤ 1 := by
    simpa only [Real.rpow_natCast,neg_mul] using ht.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [hg,eventually_gt_atTop (0:ℝ)] with M h hm n hn
  have hj : jump β M ≤ envelope β M := by
    unfold jump envelope
    exact Real.exp_le_exp.mpr (by linarith only [mul_pos hb hm])
  have he : envelope β M*jump β M = Real.exp (-(β/32)*M) := by
    unfold jump envelope
    rw [← Real.exp_add]
    congr 1
    ring
  have hw : 0 < jump β M := Real.exp_pos _
  have hx : 6*envelope β M*jump β M+3*(jump β M)^2 ≤ 9*Real.exp (-(β/32)*M) := by
    linarith only [he,mul_le_mul_of_nonneg_right hj hw.le]
  rw [le_div_iff₀ (by positivity : 0 < M^2)]
  have hn' := hn.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hm.le)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n))
    (sq_nonneg _)).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn' (by positivity)) (sq_nonneg _)).trans
    (le_trans (le_of_eq (by ring)) h))

theorem Total.bill (h : Total β K M) (hn : (n:ℝ) ≤ K*M) (hN : 1 ≤ N) (hm : N ≤ M)
    (hk : 6 ≤ B) (hd : δ ≤ 1) {E : ℕ → ℝ}
    (he : ∑ l ∈ Finset.range (n+1), E l ≤ B/N*N^(-δ)/4) :
    (∑ l ∈ Finset.range n, balance E (fun _ => envelope β M) (fun _ => jump β M) l) +
      E n < B/N*N^(-δ)/2 := by
  have hp := zero_lt_one.trans_le hN
  have h₁ : 1/M^2 ≤ 1/N^2 := by gcongr
  have h₂ : 1/N^2 < B/N*N^(-δ)/4 := by
    have hu := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hd)
    rw [Real.rpow_neg_one] at hu
    have hb : 0 < B := by linarith only [hk]
    refine lt_of_lt_of_le (b:= B/N*N⁻¹/4) ?_
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by norm_num))
    rw [show B/N*N⁻¹/4 = (B/4)/N^2 by ring]
    exact div_lt_div_of_pos_right (by linarith only [hk]) (by positivity)
  rw [Finset.sum_range_succ] at he
  simp only [balance,debit,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith only [he,(h n hn).trans_lt (h₁.trans_lt h₂)]

end Critical.Shield.Method.Vary.GridDrop
