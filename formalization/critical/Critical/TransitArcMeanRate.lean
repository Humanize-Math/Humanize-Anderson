import Critical.TransitArcLegFlatBudget

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass
set_option maxHeartbeats 230000

variable {ξ δ N M A : ℝ}

def MeanAllowance (ξ δ N : ℝ) :=
  ∀ {M A : ℝ}, N ≤ M → 0 ≤ A → A ≤ (M^4)⁻¹ →
    2101266*(N^ξ*(Real.sqrt N)⁻¹)+524288*A^2 ≤ N^(-(2*δ))/4

theorem mean_allowances (hx : 0 < ξ) (hu : ξ ≤ 1/4) (hd : δ < 1/200) :
    ∀ᶠ N in atTop, MeanAllowance ξ δ N := by
  have he : 0 < 1/2-ξ-2*δ := by linarith only [hu,hd]
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop 11000000)]
    with N hn hb M A hm ha ha'
  have hp := zero_lt_one.trans_le hn
  have h₀ : A^2 ≤ N^(ξ-1/2) := by
    have hh := ha'.trans (inv_anti₀ (pow_pos hp 4) (pow_le_pow_left₀ hp.le hm 4))
    have hg : ((N^4)⁻¹)^2 = N^((-8):ℝ) := by
      rw [inv_pow,← pow_mul,← Real.rpow_natCast N (4*2),Real.rpow_neg hp.le]
      norm_num
    exact (pow_le_pow_left₀ ha hh 2).trans (hg.trans_le
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hx])))
  have he' : N^(-(2*δ)) = N^(ξ-1/2)*N^(1/2-ξ-2*δ) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have hh : N^ξ*(Real.sqrt N)⁻¹ = N^(ξ-1/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_sub hp,← div_eq_mul_inv]
  rw [hh,he']
  linarith only [h₀,mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hp (ξ-1/2)).le,
    Real.rpow_pos_of_pos hp (ξ-1/2)]

end Critical.LinearFlow.Meter
