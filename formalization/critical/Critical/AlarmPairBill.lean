import Critical.AlarmScaleExponent

/-! A logarithmic look-back keeps the integrated two-slot velocity
small. Earlier data contribute only an exponentially damped term. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.PairHeat
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairBillFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairBillProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {A B N : ℝ}

def windowStart (N a x : ℝ) := max a (x-Real.log N)

theorem powers (hn : 0 < N) (k : ℕ) :
    budget N * small N^k = tiny N^(48 + 64*k)/2 := by
  have ht := tiny_pos hn
  have hu : allowance N = tiny N^32 := by
    rw [allowance,← tiny_64 hn,show 64 = 32*2 from rfl,pow_mul,Real.sqrt_sq (by positivity)]
  have hv : margin N = tiny N^16 := by
    rw [margin,hu,show 32 = 16*2 from rfl,pow_mul,Real.sqrt_sq (by positivity)]
  rw [budget,hv,hu,← tiny_64 hn,pow_add _ 48,pow_mul _ 64,show 48 = 16+32 from rfl,
    pow_add _ 16,div_mul_eq_mul_div]

theorem log_cost :
    ∀ᶠ N in atTop, 4*tiny N^8*Real.log N ≤ 1/8 := by
  have ht : Tendsto (fun n => 4*(Real.log n/n^(1/64:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop 1
        (by norm_num : (0:ℝ) < 1/64)).tendsto_div_nhds_zero.const_mul (4:ℝ))
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/8))] with N hn hh
  rw [tiny_pow hn,show (-1/512:ℝ)*(↑(8:ℕ)) = -(1/64) by norm_num,
    Real.rpow_neg hn.le]
  rw [div_eq_mul_inv] at hh
  linarith only [hh]

theorem time_lookback (hn : 1 ≤ N) {a x : ℝ} (ha : a ≤ x) :
    windowStart N a x ∈ Icc a x ∧ x - windowStart N a x ≤ Real.log N ∧
    Real.exp (windowStart N a x - x) ≤ Real.exp (-(x-a)) + N⁻¹ := by
  have hp := zero_lt_one.trans_le hn
  refine ⟨⟨le_max_left _ _,max_le ha (sub_le_self _ (Real.log_nonneg hn))⟩,
    sub_le_comm.mpr (le_max_right _ _),?_⟩
  unfold windowStart
  rcases max_choice a (x-Real.log N) with h|h
  · rw [h,← neg_sub x a]
    exact le_add_of_nonneg_right (by positivity)
  · rw [h,sub_right_comm,sub_self,zero_sub,Real.exp_neg,Real.exp_log hp]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem window_price (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∀ᶠ N in atTop, ∀ {a x S : ℝ} {j : ℕ}, a ≤ x → (j:ℝ) ≤ A*N → S ≤ tiny N^508 →
      S ≤ B*Real.exp (windowStart N a x-x)*tiny N^508 +
        2*(2*tiny N^760*(x-windowStart N a x)+(j:ℝ)*tiny N^1800) →
      S ≤ budget N * min (small N^11+small N^7*Real.exp (-(x-a))) (small N^7/2) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),log_cost,tiny_margins (4*B),
    tiny_margins (8*A),tiny_margins 2] with N hn hl hu hv hw
  intro a x S j hx hj hS hs
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  have ht' := tiny_small hn
  have hd := time_lookback hn hx
  have hb' : B*tiny N^508 ≤ tiny N^496/8 := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht.le ht' (by decide : (497:ℕ) ≤ 508)) hb).trans ?_
    rw [pow_succ _ 496]
    linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg ht.le 496)]
  have hj' : 2*((j:ℝ)*tiny N^1800) ≤ tiny N^752/8 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hj
      (pow_le_pow_of_le_one ht.le ht' (by decide : (753+512:ℕ) ≤ 1800))
      (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [pow_add _ 753,tiny_512 hp,pow_succ _ 752]
    have he : N*N⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    linarith only [mul_le_mul_of_nonneg_right hv (pow_nonneg ht.le 752),
      congrArg (fun z => 2*A*z*(tiny N^752*tiny N)) he]
  have hl' : 4*tiny N^760*(x-windowStart N a x) ≤ tiny N^752/8 := by
    refine (mul_le_mul_of_nonneg_left hd.2.1 (by positivity : 0 ≤ 4*tiny N^760)).trans ?_
    rw [show (760:ℕ) = 752+8 from rfl,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg ht.le 752)]
  have hh : B*Real.exp (windowStart N a x-x)*tiny N^508 ≤
      tiny N^496/8 * Real.exp (-(x-a)) + tiny N^752/8 := by
    rw [mul_right_comm]
    refine (mul_le_mul hb' hd.2.2 (by positivity) (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [← tiny_512 hp,div_mul_eq_mul_div,← pow_add]
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one ht.le ht' (by decide)) (by norm_num)
  have hk : 0 ≤ budget N := by
    have := margin_pos N
    unfold budget allowance
    positivity
  rw [mul_min_of_nonneg _ _ hk]
  refine le_min ?_ ?_
  · rw [mul_add,← mul_assoc,powers hp,powers hp]
    change S ≤ tiny N^752/2 + tiny N^496/2 * Real.exp (-(x-a))
    linarith only [hs,hj',hl',hh,pow_nonneg ht.le 752,
      mul_nonneg (pow_nonneg ht.le 496) (Real.exp_pos (-(x-a))).le]
  · rw [← mul_div_assoc,powers hp]
    change S ≤ tiny N^496/2/2
    refine hS.trans ((pow_le_pow_of_le_one ht.le ht' (by decide : (497:ℕ) ≤ 508)).trans ?_)
    rw [pow_succ _ 496]
    linarith only [mul_le_mul_of_nonneg_right hw (pow_nonneg ht.le 496)]

end Critical.Shield.Alarm.Mass.Force.PairHeat
