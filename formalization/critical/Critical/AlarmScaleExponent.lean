import Critical.AlarmScaleIntegral
import Critical.AlarmScaleRun

/-! A single small parameter records the slack in the logarithmic
moment estimates and the exponential spatial interpolation. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleExponentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

variable {N κ K H B q x : ℝ} {n α l : ℕ}

def tiny (N : ℝ) := N^(-1/512:ℝ)

theorem tiny_pos (hn : 0 < N) : 0 < tiny N := by unfold tiny; positivity

theorem tiny_small (hn : 1 ≤ N) : tiny N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)

theorem tiny_zero : Tendsto tiny atTop (𝓝 0) := by
  convert tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/512 by norm_num) using 1
  funext t
  rw [tiny,neg_div]

theorem tiny_pow {m : ℕ} (hn : 0 < N) : tiny N ^ m = N^((-1/512:ℝ)*m) := by
  rw [tiny,Real.rpow_mul_natCast hn.le]

theorem tiny_512 (hn : 0 < N) : tiny N^512 = N⁻¹ := by
  rw [tiny_pow hn]
  norm_num
  rw [Real.rpow_neg hn.le,Real.rpow_one]

theorem tiny_3072 (hn : 0 < N) : tiny N^3072 = N^(-6:ℝ) := by
  rw [tiny_pow hn]
  norm_num

theorem tiny_64 (hn : 0 < N) : tiny N^64 = small N := by
  apply (pow_left_inj₀ (by have := tiny_pos hn; positivity) (small_pos N).le
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [← pow_mul,tiny_512 hn,small_eight hn]

def quota (n : ℕ) := 48+64*(4*n+3)

theorem quota_eq (hn : 0 < N) (n : ℕ) :
    budget N * small N^(4*n+3) = tiny N^(quota n)/2 := by
  have ht := tiny_pos hn
  have hu : allowance N = tiny N^32 := by
    rw [allowance,← tiny_64 hn,show 64 = 32*2 from rfl,pow_mul,Real.sqrt_sq (by positivity)]
  have hv : margin N = tiny N^16 := by
    rw [margin,hu,show 32 = 16*2 from rfl,pow_mul,Real.sqrt_sq (by positivity)]
  rw [budget,hv,hu,← tiny_64 hn,quota,pow_add _ 48,pow_mul _ 64,show 48 = 16+32 from rfl,
    pow_add _ 16,div_mul_eq_mul_div]

theorem tiny_margins (C : ℝ) : ∀ᶠ N in atTop, C * tiny N ≤ 1/2 := by
  have hh := tiny_zero.const_mul C
  rw [mul_zero] at hh
  exact hh.eventually (ge_mem_nhds (by norm_num))

theorem quota_pay (hn : 0 < N) (hn' : n ≤ 4)
    (hu : (5+B)*tiny N ≤ 1/2) {k : ℕ} (hk : k ≤ B*N) :
    tiny N^(quota n+1) + (n:ℝ)*tiny N^(quota n+1) + (k:ℝ)*tiny N^(quota n+1+512) ≤
      budget N * small N^(4*n+3) := by
  have hp := tiny_pos hn
  have hm : (n:ℝ) ≤ 4 := by exact_mod_cast hn'
  rw [quota_eq hn,pow_add _ _ 512,tiny_512 hn,pow_succ]
  have hk' : (k:ℝ)*N⁻¹ ≤ B := by rw [← div_eq_mul_inv,div_le_iff₀ hn]; exact hk
  have hf : 1+(n:ℝ)+(k:ℝ)*N⁻¹ ≤ 5+B := by linarith
  have he := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hf hp.le).trans hu)
    (pow_nonneg hp.le (quota n))
  linarith only [he]

theorem Spread.weighted (hK : 0 ≤ K) (hH : 0 ≤ H) (hk : 0 < κ)
    (hn : 2 ≤ n) (hu : n ≤ 4) (ha : α+5 ≤ l) (hl : l ≤ 3072) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} {C : Ends (Fin n) → ℂ},
      Spread κ (Real.exp x) K C →
      (∀ z, ‖C z‖ ≤ H*tiny N^l/(Real.exp x)^(6*n)) →
      (∫ z, ‖C z‖) ≤ tiny N^α * scaling n x := by
  obtain ⟨J,hj⟩ := spatial_cost (by positivity : 0 < κ/769/64/16)
  have hJ := hj.bound
  filter_upwards [tiny_margins ((H+K)*(1+J)^7),eventually_ge_atTop (1:ℝ)] with N hp hn'
  intro x C h hB
  have ht := tiny_pos (zero_lt_one.trans_le hn')
  have ht' := tiny_small hn'
  have hg := h.refine_bound (by positivity : 0 < tiny N^4) hB
  have he := hg.integrate (by positivity) (by positivity) hu (by omega) hj
  rw [← pow_mul] at he
  have h₀ : (tiny N^4)⁻¹ * (H*tiny N^l) ≤ H*tiny N^(α+1) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ H*tiny N^((α+1)+4) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hH
      _ = _ := by rw [pow_add]; ring
  have h₁ : tiny N^(4*768)*K ≤ K*tiny N^(α+1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hK
  have hb : (∫ z, ‖C z‖) * Real.exp x ^ 4 / Real.exp x ^ (2*n) ≤ tiny N^α := by
    refine he.trans ((mul_le_mul_of_nonneg_right (add_le_add h₀ h₁) (by positivity)).trans ?_)
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le α),pow_nonneg ht.le α]
  rw [show 2*n = (2*n-4)+4 by omega,pow_add,
    mul_div_mul_right _ _ (pow_ne_zero _ (Real.exp_pos _).ne')] at hb
  exact (div_le_iff₀ (by positivity : 0 < (Real.exp x)^(2*n-4))).mp hb

end Critical.Shield.Alarm.Mass.Force
