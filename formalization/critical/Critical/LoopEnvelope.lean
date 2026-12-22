import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform Gaussian envelopes for frequency shifts. All variables
already include the heat time. In particular x = t · λ. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}

theorem envelope (hx : 0 ≤ x) :
    (1+x)^2 * Real.exp (-x) ≤ 4 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he : 1+x ≤ 2*Real.exp (x/2) := by linarith only [Real.add_one_le_exp (x/2)]
  refine (pow_le_pow_left₀ (by positivity) he 2).trans_eq ?_
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves]
  norm_num

theorem discriminant (h : ∀ u : ℝ, 0 ≤ x+A*u+B*u^2) :
    A^2 ≤ 4*B*x := by
  have hh : discrim B A x ≤ 0 := discrim_le_zero fun z => by
    linarith only [h z]
  unfold discrim at hh
  linarith only [hh]

theorem third_bound (ht : 0 ≤ t) (hx : 0 ≤ x) (hb : 0 ≤ B)
    (hu : B ≤ 256*t) (ha : A^2 ≤ 4*B*x) :
    |(6*B-A^2)*A*Real.exp (-x)| ≤ 196608*t*Real.sqrt t := by
  have hs : A^2 ≤ 1024*t*x := by
    linarith only [ha,mul_le_mul_of_nonneg_right hu hx]
  have hl : |A| ≤ 32*Real.sqrt t*(1+x) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt ht]
    linarith only [hs,mul_le_mul_of_nonneg_left
      (show x ≤ (1+x)^2 by nlinarith only [hx,sq_nonneg x]) ht]
  have hp : |6*B-A^2| ≤ 1536*t*(1+x) := by
    rw [abs_le]
    constructor <;> linarith only [hb,hu,hs,sq_nonneg A,ht,mul_nonneg ht hx]
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ 1536*t*(1+x)*(32*Real.sqrt t*(1+x))*Real.exp (-x) := by gcongr
    _ = 49152*t*Real.sqrt t*((1+x)^2*Real.exp (-x)) := by ring
    _ ≤ 49152*t*Real.sqrt t*4 := mul_le_mul_of_nonneg_left (envelope hx) (by positivity)
    _ = _ := by ring

end Critical.TwoLoop.Return.Difference
