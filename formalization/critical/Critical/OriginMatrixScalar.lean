import Critical.LoopKineticSlope
import Critical.ModulationGreen

/-! Scale-correct scalar derivative bounds for the short-time inverse.
The time in the second derivative estimate is retained. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference.GreenJet
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 320000
variable {x v m u t r A B D E : ℝ} {Q G : KineticMatrix}
local notation "I" => Grid 4
local notation "K" => cutoffGreenSymbol
local notation "H" => freeHeatSymbol

def grad (t x : ℝ) := (t * H t x - K t x) / x
def hess (t x : ℝ) := (-t^2 * H t x - 2*grad t x) / x

theorem derivK (t : ℝ) (hx : 0 < x) :
    HasDerivAt (K t) (grad t x) x := by
  have he := hasDerivAt_id' x
  convert (((he.const_mul (-t)).exp.const_sub 1).div he hx.ne') using 1
  unfold grad cutoffGreenSymbol freeHeatSymbol
  field_simp
  ring

theorem derivGrad (t : ℝ) (hx : 0 < x) :
    HasDerivAt (grad t) (hess t x) x := by
  have he := hasDerivAt_id' x
  convert ((((he.const_mul (-t)).exp.const_mul t).sub (derivK t hx)).div he hx.ne') using 1
  unfold hess grad freeHeatSymbol
  field_simp
  ring

theorem charge (t : ℝ) (hx : 0 < x) : x*K t x ≤ 1 := by
  rw [cutoffGreenSymbol,mul_div_cancel₀ _ hx.ne']
  exact sub_le_self _ (Real.exp_pos _).le

theorem half (ht : 0 < t) (hx : 0 < x) :
    Real.sqrt x*K t x ≤ Real.sqrt t := by
  have h := (cutoffGreenSymbol_pos ht hx).le
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg t)
  rw [mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt ht.le,sq,← mul_assoc]
  exact (mul_le_of_le_one_left h (charge t hx)).trans (cutoffGreenSymbol_le_time hx)

theorem grad_bound (ht : 0 < t) (hx : 0 < x) :
    x*|grad t x| ≤ K t x := by
  have hp : 0 < H t x := Real.exp_pos _
  rw [grad,abs_div,abs_of_pos hx,mul_div_cancel₀ _ hx.ne',
    abs_of_nonpos (sub_nonpos.mpr (Kinetic.heat_le t hx))]
  linarith only [mul_pos ht hp]

theorem hess_bound (ht : 0 < t) (hx : 0 < x) :
    x^2*|hess t x| ≤ 3*t := by
  have hp : 0 < H t x := Real.exp_pos _
  have hk : K t x ≤ t := cutoffGreenSymbol_le_time hx
  have hh := (mul_le_mul_of_nonneg_left (Kinetic.heat_le t hx) hx.le).trans (charge t hx)
  rw [hess,abs_div,abs_of_pos hx,sq x,mul_assoc,mul_div_cancel₀ _ hx.ne']
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hx.le).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos hp,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos
    (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left hh ht.le,grad_bound ht hx,hk]

end Critical.TwoLoop.Return.Difference.GreenJet
