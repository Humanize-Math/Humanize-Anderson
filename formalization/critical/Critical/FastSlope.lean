import Critical.FastEntry
import Critical.AlarmMassTheta

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

variable {s t x q m : ℝ}

def corrSlope (t x q : ℝ) :=
  q * (1 - t*x - t*correctionSymbol t x) / (Real.exp (t*x)-1)

theorem corrSlope_deriv {f : ℝ → ℝ} (ht : 0 < t) (hx : 0 < f s)
    (h : HasDerivAt f q s) :
    HasDerivAt (fun u => correctionSymbol t (f u)) (corrSlope t (f s) q) s := by
  have he := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))).ne'
  apply HasDerivAt.congr_deriv (h.div ((h.const_mul t).exp.sub_const 1) he)
  unfold corrSlope correctionSymbol
  field_simp [he]
  ring

theorem corrSlope_le (ht : 0 < t) (hx : 0 < x) (hq : |q| ≤ x) :
    |corrSlope t x q| ≤ correctionSymbol t x * (2+t*x) := by
  have hc := correctionSymbol_pos ht hx
  have hu : t*correctionSymbol t x ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ ht).mp ((correctionSymbol_le_inv_time ht hx).trans_eq (one_div _).symm)
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))
  rw [corrSlope,abs_div,abs_of_pos he,abs_mul]
  have hv : |1-t*x-t*correctionSymbol t x| ≤ 2+t*x := by
    rw [abs_le]
    constructor <;> linarith only [hu,mul_pos ht hc,mul_pos ht hx]
  exact (div_le_div_of_nonneg_right (mul_le_mul hq hv (abs_nonneg _) hx.le) he.le).trans_eq
    (by rw [correctionSymbol,div_mul_eq_mul_div])

theorem corrCost (ht : 0 < t) (hx : 0 < x) (hm : m/2 ≤ x) :
    correctionSymbol t x * (2+t*x) ≤ 16/t * freeHeatSymbol (t/4) m := by
  have hc := correctionSymbol_pos ht hx
  have hu : t*correctionSymbol t x ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ ht).mp ((correctionSymbol_le_inv_time ht hx).trans_eq (one_div _).symm)
  have he : correctionSymbol t x * (Real.exp (t*x)-1) = x :=
    div_mul_cancel₀ _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))).ne'
  have hb : t*correctionSymbol t x * Real.exp (t*x) ≤ 2+t*x := by
    linarith only [hu,congrArg (t*·) he]
  have hd : 2+t*x ≤ 4*Real.exp (t*x/4) := by
    linarith only [Real.add_one_le_exp (t*x/4)]
  apply le_of_mul_le_mul_right _ (mul_pos ht (Real.exp_pos (t*x)))
  calc
    _ ≤ (2+t*x)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ 2+t*x by positivity)]
    _ ≤ (4*Real.exp (t*x/4))^2 := pow_le_pow_left₀ (by positivity) hd _
    _ = 16/t * Real.exp (-(t*x)/2) * (t*Real.exp (t*x)) := by
      rw [mul_pow,sq (Real.exp _),← Real.exp_add,mul_mul_mul_comm (16/t),
        div_mul_cancel₀ _ ht.ne',← Real.exp_add]
      congr 2
      · norm_num
      · ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hm ht.le]

end Critical.LinearFlow.Meter

