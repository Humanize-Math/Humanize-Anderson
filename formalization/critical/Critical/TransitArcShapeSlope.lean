import Critical.TransitArcCellBend
import Critical.OriginMatrixSymbols

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

namespace Shape
variable {s t x q h v m u r A B D E : ℝ}
local notation "F" => correctionSymbol

def first (t x : ℝ) := corrSlope t x 1

def next (t x : ℝ) :=
  (-(t*x+2*t*F t x)*first t x - t*F t x)/x

def third (t x : ℝ) :=
  (-(1+t*x+2*t*F t x)*next t x - 2*t*first t x*(1+first t x))/x

theorem corr_eq (t x q : ℝ) : corrSlope t x q = q*first t x := by
  rw [first,corrSlope,corrSlope]
  ring

theorem d_first (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (first t) (next t x) x := by
  have he := corrBend_deriv ht hx (hasDerivAt_id' x)
  refine he.congr_deriv ?_
  rw [next,first,corrSlope_factor hx,corrBend]
  field_simp
  ring

theorem d_next (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (next t) (third t x) x := by
  have hd : HasDerivAt (F t) (first t x) x := corrSlope_deriv ht hx (hasDerivAt_id' x)
  have he := d_first ht hx
  have hp := hasDerivAt_id' x
  have ha := ((hp.const_mul t).add (hd.const_mul (2*t))).neg
  refine HasDerivAt.congr_deriv (((ha.mul he).sub (hd.const_mul t)).div hp hx.ne') ?_
  dsimp only
  rw [third,next]
  field_simp
  ring

theorem scale (ht : 0 < t) (hx : 0 < x) :
    t*F t x ≤ 1 ∧ 1 ≤ t*x+t*F t x := by
  refine ⟨?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ht).mp ((correctionSymbol_le_inv_time ht hx).trans_eq (one_div _).symm)
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))
  have hh := Real.add_one_le_exp (-(t*x))
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hh
  rw [correctionSymbol,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ he]
  linarith only [hh]

theorem first_le (ht : 0 < t) (hx : 0 < x) : |first t x| ≤ t*F t x := by
  have hf := correctionSymbol_pos ht hx
  have he : |1-t*x-t*F t x| ≤ t*x := by
    rw [abs_le]
    constructor <;> linarith only [scale ht hx,mul_pos ht hx]
  rw [first,corrSlope_factor hx,abs_mul,abs_of_pos (by positivity : 0 < 1/x*F t x)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  field_simp
  ring

end Shape
end Critical.LinearFlow.Meter
