import Critical.RecordedEnd

/-! Quantitative errors in the comparison with the positive inverse.
The local insertion cost need not tend to zero in trace norm. The
translation factor supplies the gain exp(-2 r N). -/
noncomputable section
namespace Critical.ShortTest
open Filter Topology MeasureTheory Modes
set_option maxHeartbeats 950000

theorem exp_payment (K b : ℝ) (hb : 0 < b) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, K * Real.exp (-b*N) ≤ c*(N⁻¹)^p := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p:ℝ) b hb).const_mul K
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds hc),eventually_gt_atTop (0:ℝ)] with N h hn
  rw [Real.rpow_natCast] at h
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hn _)]
  exact le_trans (le_of_eq (by ring)) h

namespace PositiveEnd
open RealAxis.HeatSymbol
variable {β : ℝ}

theorem eventual_cost (hβ : 0 < β) (δ B : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → D ≤ Real.exp (2*β*N) →
    cost D δ B (β*N) N (Real.exp (-20*β*N)) ≤ Real.exp (100*β*N) := by
  let c := countConstant δ B
  let A := 8*ScreenCount.traceConstant/(10*δ)
  let L := c/(10*δ)^2 + 8*c*Real.exp 2
  have hc : 0 ≤ c := countConstant_nonneg _ _
  have hL : 0 ≤ L := by unfold L; positivity
  have he := exp_payment A (76*β) (by positivity) 0 (show (0:ℝ)<1/2 by norm_num)
  have he' := exp_payment (2*L) (120*β) (by positivity) 1 (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [he,he',eventually_ge_atTop (1:ℝ)] with N he he' hn
  intro D hD hu
  have hn' := zero_lt_one.trans_le hn
  have ht : traceBound D δ B (β*N) N ≤ 2*L*N := by
    have hu' : D^2 * time (β*N)^2 ≤ 1 := by
      rw [← mul_pow]
      have h := mul_le_mul_of_nonneg_right hu (time_pos (β*N)).le
      rw [time,← Real.exp_nat_mul,← Real.exp_add] at h
      push_cast at h
      rw [show 2*β*N + 2*-(β*N) = 0 by ring,Real.exp_zero] at h
      rw [two_mul,Real.exp_add,← sq] at h
      exact pow_le_one₀ (mul_nonneg (zero_le_one.trans hD) (time_pos _).le) h
    have hd' : c*D^2*((10*δ/time (β*N))^2)⁻¹ ≤ c/(10*δ)^2 := by
      rw [div_pow,inv_div,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity),mul_assoc]
      exact mul_le_of_le_one_right hc hu'
    change c*D^2*((10*δ/time (β*N))^2)⁻¹ + 8*c*Real.exp 2*(N+1) ≤ _
    unfold L
    linarith only [hd',mul_le_mul_of_nonneg_left hn (show 0 ≤ c/(10*δ)^2 by positivity),
      mul_le_mul_of_nonneg_left hn (show 0 ≤ 8*c*Real.exp 2 by positivity),
      show 0 ≤ c/(10*δ)^2 by positivity]
  rw [pow_zero,mul_one] at he
  rw [pow_one,← div_eq_mul_inv,le_div_iff₀ hn'] at he'
  have h₁ := mul_le_mul_of_nonneg_right he (Real.exp_pos (100*β*N)).le
  have h₂ := mul_le_mul_of_nonneg_right he' (Real.exp_pos (100*β*N)).le
  rw [mul_assoc,← Real.exp_add] at h₁
  rw [mul_right_comm _ N,mul_assoc (2*L),← Real.exp_add] at h₂
  unfold cost
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)).trans ?_
  have hE : (Real.exp (-20*β*N))⁻¹ * (8*ScreenCount.traceConstant*Real.exp (6*(β*N))) *
      (10*δ/time (β*N))⁻¹ = A*Real.exp (-(76*β)*N+100*β*N) := by
    unfold A time
    rw [inv_div,← Real.exp_neg,← Real.exp_nat_mul]
    push_cast
    rw [show -(76*β)*N+100*β*N = -(-20*β*N)+(6*(β*N)+2*-(β*N)) by ring,
      Real.exp_add,Real.exp_add]
    ring
  rw [hE,show -20*β*N = -(120*β)*N+100*β*N by ring]
  refine le_trans (le_of_eq ?_) ((add_le_add h₁ h₂).trans_eq ?_)
  · ring
  · ring

end PositiveEnd
end Critical.ShortTest
