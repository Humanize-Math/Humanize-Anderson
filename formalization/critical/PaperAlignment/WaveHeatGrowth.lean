import PaperAlignment.WaveProbeGrowth
import PaperAlignment.WaveAverageInverse
import Critical.ReadoutBudget

/-! Simultaneous frequency control for the fixed probes and the growing box. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000


namespace Growth

open Single
variable {j k : ℕ} {x : ℝ}

def Small (j k : ℕ) (p : Grid 4) :=
  (upper j k)^2 * (1+frequency p) ≤ 1

theorem freq_nn (p : Grid 4) : 0 ≤ frequency p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem low (j : ℕ) (C : ℝ) :
    ∀ᶠ k in atTop, (upper j k)^2 * (C * scale k^2) ≤ 1 := by
  have hb : 0 < 4*Single.beta j := by unfold Single.beta b; positivity
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ)
    (4*Single.beta j) hb).comp scale_tendsto).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with k hk
  simp only [Function.comp_apply,Real.rpow_two] at hk
  refine le_trans (le_of_eq ?_) (le_of_lt hk)
  rw [upper,← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem low_fixed (j : ℕ) (p : Grid 4) : ∀ᶠ k in atTop, Small j k p := by
  filter_upwards [low j (1+frequency p)] with k hk
  have hn : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
    (add_nonneg zero_le_one (freq_nn p)) (one_le_pow₀ hn)) (sq_nonneg _)).trans hk

theorem low_box (j : ℕ) : ∀ᶠ k in atTop, ∀ p : WaveIndex (2^k), Small j k (momentum p) := by
  filter_upwards [low j (1+4*(2*Real.pi)^2)] with k hk
  intro p
  have hn : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have he := Kernel.momentum_energy p
  rw [show ((2^k:ℕ):ℝ) = scale k by simp [scale]] at he
  refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans hk
  exact (add_le_add (one_le_pow₀ (n := 2) hn) he).trans_eq (by ring)

theorem heat_bounds {p : Grid 4} (h : Small j k p) :
    0 < heat (upper j k) p ∧ heat (upper j k) p ≤ 1 ∧
    (heat (upper j k) p)⁻¹ ≤ 2*size j k ∧
    Real.exp ((radius j k)^2*(1+frequency p)) ≤ Real.exp 1 ∧
    Real.exp ((radius j k)^2*(1+frequency p/2)) ≤ Real.exp 1 := by
  have hf := freq_nn p
  have hu : 0 < (upper j k)^2 := by unfold upper; positivity
  have hh : 0 < 1+frequency p := by positivity
  have hb : (upper j k)^2/2 ≤ heat (upper j k) p ∧ heat (upper j k) p ≤ (upper j k)^2 := by
    obtain ⟨hl,hr⟩ := Readout.Parameters.kernel_bounds (mul_pos hu hh) h
    rw [heat,neg_mul,le_div_iff₀ hh,div_le_iff₀ hh]
    exact ⟨(le_of_eq (by ring)).trans hl,hr⟩
  obtain ⟨_,h₁,h₂,_,_,h₃⟩ := basic j k
  have hr := (mul_le_mul_of_nonneg_right h₃ hh.le).trans h
  refine ⟨(half_pos hu).trans_le hb.1,hb.2.trans h₂,?_,Real.exp_le_exp.mpr hr,
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (by linarith : 1+frequency p/2 ≤ 1+frequency p)
      (sq_nonneg _)).trans hr)⟩
  rw [← one_div]
  refine (one_div_le_one_div_of_le (half_pos hu) hb.1).trans ?_
  rw [one_div,inv_div,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h₁ (by norm_num)

end Growth
end Critical.Waves
