import Critical.LoopAsymptotic

/-! Uniformity on a strip. The window for ℓ² contains the
manuscript choice ℓ ≍ n^(1/100). No differentiation of the
endpoint remainder is required. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}
variable (m : UnitTorusMollifier) {L ε ℓ : ℝ} {k : Grid 4}

variable {N δ B : ℝ}

structure Window (N ℓ : ℝ) : Prop where
  positive : 1 ≤ ℓ
  lower : N^(1/100:ℝ) ≤ ℓ^2
  upper : ℓ^2 ≤ N

namespace Window

theorem sizes (h : Window N ℓ) (hn : 2 ≤ N) (hl : N ≤ L) :
    2*ℓ^2 ≤ L^2 := by
  have hh : 2 ≤ L := hn.trans hl
  nlinarith only [h.upper,hl,hh]

theorem mesh (h : Window N ℓ) (hn : 1 ≤ N) (hl : N ≤ L) (hd : δ ≤ 1/100) :
    ℓ^2/L^2 ≤ N^(-δ) := by
  have hp := zero_lt_one.trans_le hn
  calc
    _ ≤ N/N^2 := by have := h.upper;gcongr
    _ = N^((-1):ℝ) := by rw [Real.rpow_neg_one];field_simp;ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])

theorem ultraviolet (h : Window N ℓ) (hn : 1 ≤ N) (hd : δ ≤ 1/100) :
    1/ℓ^2 ≤ N^(-δ) := by
  have hp := zero_lt_one.trans_le hn
  rw [Real.rpow_neg hp.le,← one_div (N^δ)]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp δ)
    ((Real.rpow_le_rpow_of_exponent_le hn hd).trans h.lower)

theorem logarithm (h : Window N ℓ) (hn : 1 ≤ N) (B : ℝ) :
    Real.log ℓ+|B| ≤ (4+|B|)*N^(1/4:ℝ) := by
  have hp := zero_lt_one.trans_le hn
  have hz : ℓ ≤ N := by nlinarith only [h.positive,h.upper]
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (1/4))
  rw [Real.log_rpow hp] at hl
  have hb := mul_le_mul_of_nonneg_left
    (Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/4)) (abs_nonneg B)
  linarith only [hb,hl,Real.log_le_log (zero_lt_one.trans_le h.positive) hz]

theorem log_cost (h : Window N ℓ) (hn : 1 ≤ N) (hd : δ ≤ 1/100) (B : ℝ) :
    33*(2/Real.sqrt N)*(Real.log ℓ+|B|) ≤ 66*(4+|B|)*N^(-δ) := by
  have hp := zero_lt_one.trans_le hn
  refine (mul_le_mul_of_nonneg_left (h.logarithm hn B) (by positivity :
    0 ≤ 33*(2/Real.sqrt N))).trans ?_
  calc
    _ = 66*(4+|B|)*N^((1/4:ℝ)-1/2) := by
      rw [Real.rpow_sub hp,Real.sqrt_eq_rpow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])) (by positivity)

end Window
end Critical.TwoLoop.Return
