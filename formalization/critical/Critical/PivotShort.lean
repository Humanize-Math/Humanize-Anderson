import Critical.PivotGeometry

/-! Scale separation at the initial block, in the coordinates of the
actual cutoff. Rounding the mesh and crossing an integer cost only
fixed factors in the microscopic estimates. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
set_option maxHeartbeats 320000

variable {N A B θ C L t x y g : ℝ} {j k : ℕ}


def stretch (N A θ L : ℝ) := radius N A θ 0 / Real.exp (-L)
def amplitude (N A θ L g : ℝ) := g * stretch N A θ L ^ 2

namespace Fit
variable (p : Fit N A θ)
include p

theorem stretch_range (hl : A ≤ L) (hu : L ≤ A+1) :
    N^(1/100:ℝ)/2 ≤ stretch N A θ L ∧ stretch N A θ L ≤ Real.exp 1*N^(1/100:ℝ) := by
  have hn := zero_lt_one.trans p.positive
  have he := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hl)) (Real.rpow_nonneg hn.le (1/100:ℝ))
  have hs := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show -A ≤ 1 + -L by linarith only [hu]))
    (Real.rpow_nonneg hn.le (1/100:ℝ))
  rw [Real.exp_add] at hs
  rw [stretch,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  exact ⟨le_trans (by linarith only [he]) p.first.1,p.first.2.trans
    (by linarith only [hs])⟩

theorem smoothing (hl : A ≤ L) (hu : L ≤ A+1) :
    (stretch N A θ L ^ 2)⁻¹ ≤ 4*N^(-1/50:ℝ) := by
  have hn := zero_lt_one.trans p.positive
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ N^(1/100:ℝ)/2) (p.stretch_range hl hu).1 2
  rw [div_pow,← Real.rpow_mul_natCast hn.le] at he
  norm_num at he
  rw [neg_div,Real.rpow_neg hn.le]
  exact (inv_anti₀ (by positivity) he).trans_eq (by ring)

theorem amplitude_square (hl : A ≤ L) (hu : L ≤ A+1) (hq : g^2*N ≤ 64) :
    amplitude N A θ L g ^ 2 ≤ 64*Real.exp 4*N^(-24/25:ℝ) := by
  have hn := zero_lt_one.trans p.positive
  have he := pow_le_pow_left₀ (div_pos (p.pos (Nat.zero_le _)) (Real.exp_pos _)).le
    (p.stretch_range hl hu).2 4
  have hh := (le_div_iff₀ hn).mpr hq
  rw [amplitude,mul_pow,← pow_mul]
  refine (mul_le_mul hh he (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hn.le,← Real.exp_nat_mul,
    div_eq_mul_inv,← Real.rpow_neg_one,show (-24/25:ℝ) = -1+1/100*(4:ℕ) by norm_num,
    Real.rpow_add hn]
  norm_num
  ring

end Fit
end Critical.Tangent.Radii
