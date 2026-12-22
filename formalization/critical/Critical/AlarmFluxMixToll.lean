import Critical.AlarmFluxMixCharge
import Critical.AlarmFluxMixFee
import Critical.AlarmScaleExponent

/-! The logarithmic window pays less than one sixteenth of a
power of the microscopic logarithm, uniformly in the cut index. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open Filter Mass.Force
open scoped Topology
set_option maxHeartbeats 880000
set_option maxRecDepth 3400

variable {C A n d M y : ℝ}

theorem toll_mono_square (hc : 0 ≤ C) (ha : 0 ≤ A) (hy : 0 ≤ y) (hu : y ≤ 1) (h : n ≤ y^2) :
    toll C (A*n) ≤ toll C A*y := by
  have he : Real.sqrt (A*n) ≤ Real.sqrt A * y := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h ha)).trans_eq ?_
    rw [Real.sqrt_mul ha,Real.sqrt_sq hy]
  rw [toll,toll,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (h.trans (by rw [sq]; exact mul_le_of_le_one_right hy hu)) ha) he) hc

theorem bill_slack : ∀ᶠ n in atTop, billJ n ≤ tiny n^192 ∧ Real.log n * tiny n ≤ 1 := by
  have ht := (isLittleO_log_rpow_rpow_atTop ((8:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/512)).tendsto_div_nhds_zero.const_mul (257:ℝ)
  simp only [Real.rpow_natCast,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℝ)] with n hh hl hn
  have hp := tiny_pos (zero_lt_one.trans_le hn)
  have he : tiny n = (n^(1/512:ℝ))⁻¹ := by rw [tiny,neg_div,Real.rpow_neg (zero_le_one.trans hn)]
  rw [div_eq_mul_inv,← he] at hh
  have hl' : 0 ≤ Real.log n := Real.log_nonneg hn
  have h₁ := one_le_pow₀ (n := 8) hl
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.log n)
    (by linarith only [hl] : 1+Real.log n ≤ 2*Real.log n) 8
  rw [mul_pow] at h₂
  have h₃ : ((1+Real.log n)^8 + 1) * tiny n ≤ 1 := by
    refine le_trans (b := 257*(Real.log n^8*tiny n)) ?_ hh
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂]) hp.le
  refine ⟨?_,(mul_le_mul_of_nonneg_right (le_trans
    (le_add_of_nonneg_left zero_le_one) ((le_self_pow₀
      (le_add_of_nonneg_right hl') (by decide : (8:ℕ) ≠ 0)).trans
        (le_add_of_nonneg_right zero_le_one))) hp.le).trans h₃⟩
  have hr : 1/Real.sqrt n = tiny n^256 := by
    rw [one_div,Real.sqrt_eq_rpow,tiny_pow (zero_lt_one.trans_le hn)]
    norm_num
    rw [Real.rpow_neg (zero_le_one.trans hn)]
  rw [billJ,amount,Increment.small,hr,Nat.cast_one,Real.sqrt_one,← mul_add,mul_comm,
    show (256:ℕ)=1+255 from rfl,pow_add _ 1 255,pow_one,← mul_assoc]
  exact (mul_le_of_le_one_left (by positivity : 0 ≤ tiny n^255) h₃).trans
    (pow_le_pow_of_le_one hp.le (tiny_small hn) (by decide))

theorem jump_toll {U : ℝ} (hu : 0 ≤ U) (hc : 0 ≤ C) (ha : 0 ≤ A) (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ k : ℕ, (k:ℝ) ≤ M*n →
      (k:ℝ)*(U*toll C (A*Real.exp (-(d*n)))) ≤ n⁻¹ := by
  have hh : 0 ≤ U*toll C A := by unfold toll; positivity
  filter_upwards [scalar_fee (M := M) (half_pos hd) hh,eventually_ge_atTop (1:ℝ)]
    with n he hn
  intro k hk
  let y := Real.exp (-(d/2*n))
  have hy : 0 < y := Real.exp_pos _
  have hn' := zero_lt_one.trans_le hn
  have hu' : y ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hl : Real.exp (-(d*n)) ≤ y^2 := by
    unfold y
    rw [sq,← Real.exp_add,show -(d/2*n)+ -(d/2*n) = -(d*n) by ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (toll_mono_square hc ha hy.le hu' hl) hu) (Nat.cast_nonneg k)).trans ?_
  rw [← mul_assoc U]
  exact (he k hk).trans (by rw [one_div]; exact
    (inv_le_inv₀ (by positivity) hn').mpr (le_self_pow₀ hn (by decide)))

theorem time_toll {U : ℝ} (hu : 0 ≤ U) (hc : 0 ≤ C) (ha : 0 ≤ A) :
    ∀ᶠ n in atTop, U*toll C (A*billJ n) ≤ tiny n^64 ∧
      U*toll C (A*billJ n) * Real.log n ≤ tiny n^64 := by
  let D := U*toll C A
  have hd : 0 ≤ D := by unfold D toll; positivity
  have ht := (tiny_zero.pow 31).const_mul D
  rw [zero_pow (by decide : (31:ℕ) ≠ 0),mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),bill_slack,eventually_ge_atTop (1:ℝ)]
    with n hh hl hn
  have hp := tiny_pos (zero_lt_one.trans_le hn)
  have he : billJ n ≤ (tiny n^96)^2 := by rw [← pow_mul]; exact hl.1
  have hu' := pow_le_one₀ hp.le (tiny_small hn) (n := 96)
  have hf : U*toll C (A*billJ n) ≤ tiny n * tiny n^64 := by
    refine (mul_le_mul_of_nonneg_left (toll_mono_square hc ha
      (by positivity) hu' he) hu).trans ?_
    rw [← mul_assoc,show (96:ℕ) = 31+65 from rfl,pow_add _ 31 65,← mul_assoc,
      pow_succ' _ 64]
    exact mul_le_of_le_one_left (by positivity) hh
  refine ⟨hf.trans (mul_le_of_le_one_left (by positivity) (tiny_small hn)),
    (mul_le_mul_of_nonneg_right hf (Real.log_nonneg hn)).trans ?_⟩
  rw [mul_comm _ (Real.log n),← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hl.2

theorem all_toll {S C₀ A₀ C₁ A₁ C₂ A₂ G : ℝ}
    (hs : 0 ≤ S) (h₀ : 0 ≤ C₀) (ha₀ : 0 ≤ A₀) (h₁ : 0 ≤ C₁) (ha₁ : 0 ≤ A₁)
    (h₂ : 0 ≤ C₂) (ha₂ : 0 ≤ A₂) (hd : 0 < d) (hg : 0 ≤ G) :
    ∀ᶠ n in atTop, ∀ k : ℕ, (k:ℝ) ≤ M*n →
      ((1+S)*toll C₀ (A₀*billJ n)+G*n⁻¹) +
        (1+S)*toll C₁ (A₁*billJ n)*Real.log n +
          (k:ℝ)*((1+S)*toll C₂ (A₂*Real.exp (-(d*n)))) ≤ tiny n^32 := by
  have hu : 0 ≤ 1+S := by positivity
  have ht := (tiny_zero.pow 32).const_mul (3+G)
  rw [zero_pow (by decide : (32:ℕ) ≠ 0),mul_zero] at ht
  filter_upwards [time_toll hu h₀ ha₀,time_toll hu h₁ ha₁,jump_toll (M := M) hu h₂ ha₂ hd,
    ht.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)] with n h₃ h₄ h₅ hh hn
  intro k hk
  have hp := tiny_pos (zero_lt_one.trans_le hn)
  have hi : n⁻¹ ≤ tiny n^64 := by
    rw [← tiny_512 (zero_lt_one.trans_le hn)]
    exact pow_le_pow_of_le_one hp.le (tiny_small hn) (by decide)
  refine (add_le_add (add_le_add (add_le_add h₃.1 (mul_le_mul_of_nonneg_left hi hg))
    h₄.2) ((h₅ k hk).trans hi)).trans ?_
  refine le_trans (b := (3+G)*tiny n^64) (le_of_eq ?_) ?_
  · ring
  rw [show (64:ℕ) = 32+32 from rfl,pow_add _ 32 32,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hh

end Critical.Shield.Alarm.OffBall.Source.Mark

