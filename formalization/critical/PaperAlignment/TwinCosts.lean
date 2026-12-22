import PaperAlignment.WaveLossGrowth

/-! A common Lipschitz and supremum bound for the eleven diagonal
tests. The finite-law approximation can absorb this bound even with
the cubic precision required for the truncated variance. -/
noncomputable section
namespace Critical.Twin
open PAM4D FixedMass MeasureTheory Readout Filter Topology Waves
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

theorem twin_prices {α : ℝ} (ha : 0 < α) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∃ M : ℝ, 1 ≤ M ∧
      (∀ l ∈ insert (0 : Grid 4) directions, diagPrice j k l ≤ M) ∧
      ∀ μ ρ : Law, Paper.BL.ld μ ρ ≤ Real.exp (-α*scale k) →
        M * Paper.BL.ld μ ρ ≤ 1/(scale k)^3 := by
  have hb : ∀ᶠ j in atTop, 38*Single.b j < α/2 :=
    (show Tendsto (fun j => 38*Single.b j) atTop (𝓝 0) by
      simpa only [mul_zero] using Single.b_zero.const_mul (38:ℝ)).eventually
        (gt_mem_nhds (half_pos ha))
  filter_upwards [hb] with j hj
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ)
    (α/2) (half_pos ha)).comp scale_tendsto
  have hf : ∀ᶠ k in atTop, ∀ p ∈ insert (0 : Grid 4) directions, Growth.Small j k p :=
    (Filter.eventually_all_finset _).mpr (fun p _ => Growth.low_fixed j p)
  filter_upwards [Growth.normalized j,hf,
    (Growth.grows j).eventually (eventually_ge_atTop 1),
    hp.eventually (gt_mem_nhds zero_lt_one)] with k h hlow hx hk
  refine ⟨(Growth.size j k)^38,one_le_pow₀ hx,fun p hmem => (h _ (hlow p hmem)).1,?_⟩
  intro μ ρ hd
  have hn := scale_pos k
  have hm : (Growth.size j k)^38 = Real.exp (38*Single.b j*scale k) := by
    unfold Growth.size
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hc : scale k ^ 3 * Real.exp (-(α/2) * scale k) < 1 := by
    simpa only [Function.comp_apply, show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
      using hk
  rw [hm]
  refine (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,le_div_iff₀ (pow_pos hn _),mul_comm]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
    (pow_nonneg hn.le _)).trans hc.le

end Critical.Twin
end
