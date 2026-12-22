import PaperAlignment.WaveSumGrowth
import PaperAlignment.WavePricedTest

/-! Any fixed exponential approximation rate can pay for the entire
coupling readout, for all sufficiently late rows of the single schedule. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000


namespace Growth

open Single
variable {j k : ℕ} {x : ℝ}

theorem cost_bound (j : ℕ) :
    ∀ᶠ k in atTop, lossPrice j k ≤ Real.exp (164*b j*scale k) := by
  filter_upwards [density_bound j,variance_bound j,scale_bound j,
    (grows j).eventually (eventually_ge_atTop (8*(2*Real.pi^2))),
    (grows j).eventually (eventually_ge_atTop 2)] with k hd hv hs hc hx
  let x := size j k
  have hn := scale_pos k
  have hx' : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 2).trans hx
  have hx₀ : 0 ≤ x := zero_le_one.trans hx'
  have hc' : 2*(2*Real.pi^2) ≤ x :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (by positivity)).trans hc
  suffices hh : lossPrice j k ≤ x^164 by
    refine hh.trans_eq ?_
    unfold x size
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  refine max_le (one_le_pow₀ hx') ?_
  have h₁ : 2*(2*Real.pi^2)*(scale k)^2*densityPrice j k ≤ x^163 := by
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hc' (pow_le_pow_left₀ hn.le hs 2)
      (sq_nonneg _) hx₀) (by positivity)).trans_eq (by ring)
  have h₂ : 8*(2*Real.pi^2)*((scale k)^2)^2*varPrice j k ≤ x^48 := by
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hc
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hn.le hs 2) 2)
      (sq_nonneg _) hx₀) (by positivity)).trans_eq (by ring)
  refine (add_le_add h₁ (h₂.trans (pow_le_pow_right₀ hx' (by decide : (48:ℕ) ≤ 163)))).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq (by ring)

end Growth

attribute [local instance] Critical.fourier_separable

theorem loss_transfer {α : ℝ} (ha : 0 < α) :
    ∀ᶠ j in atTop, ∀ᶠ k in atTop, ∀ μ ρ : Law,
      Paper.BL.ld μ ρ ≤ Real.exp (-α*scale k) →
      lossPrice j k * Paper.BL.ld μ ρ ≤ 1/scale k := by
  have ht := Single.b_zero
  have hb : ∀ᶠ j in atTop, 164*Single.b j < α/2 :=
    (show Tendsto (fun j => 164*Single.b j) atTop (𝓝 0) by
      simpa only [mul_zero] using ht.const_mul (164:ℝ)).eventually (gt_mem_nhds (half_pos ha))
  filter_upwards [hb] with j hj
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ)
    (α/2) (half_pos ha)).comp scale_tendsto
  filter_upwards [Growth.cost_bound j,hp.eventually (gt_mem_nhds zero_lt_one)] with k h hk
  intro μ ρ hd
  refine (mul_le_mul h hd (Paper.BL.nonneg _ _) (Real.exp_pos _).le).trans ?_
  simp only [Function.comp_apply,Real.rpow_one] at hk
  rw [← Real.exp_add,le_div_iff₀ (scale_pos k),mul_comm]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [scale_pos k]))
    (scale_pos k).le).trans (le_of_lt hk)

end Critical.Waves
