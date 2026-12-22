import Critical.LoopCentral
import Critical.LoopEnvelope

/-! The central heat difference approximates the negative
directional Hessian with an error uniform in the lattice mode. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}

def poly (x A B u : ℝ) := x+A*u+B*u^2
def slope (A B u : ℝ) := A+2*B*u
def curvature (x A B : ℝ) := (2*B-A^2)*Real.exp (-x)
def centered (x A B : ℝ) :=
  2*Real.exp (-x) - Real.exp (-(x+A+B)) - Real.exp (-(x-A+B))

theorem poly_deriv (x A B u : ℝ) : HasDerivAt (poly x A B) (slope A B u) u := by
  convert (((hasDerivAt_id' u).const_mul A).const_add x).add
    (((hasDerivAt_id' u).pow 2).const_mul B) using 1
  unfold slope
  ring

theorem slope_deriv (A B u : ℝ) : HasDerivAt (slope A B) (2*B) u := by
  simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (2*B)).const_add A

theorem heat_deriv (x A B u : ℝ) :
    HasDerivAt (fun z => Real.exp (-poly x A B z))
      (-slope A B u*Real.exp (-poly x A B u)) u := by
  convert (poly_deriv x A B u).neg.exp using 1
  ring

theorem heat_second (x A B u : ℝ) :
    HasDerivAt (fun z => -slope A B z*Real.exp (-poly x A B z))
      (-curvature (poly x A B u) (slope A B u) B) u := by
  convert (slope_deriv A B u).neg.mul (heat_deriv x A B u) using 1
  unfold curvature
  ring

theorem heat_third (x A B u : ℝ) :
    HasDerivAt (fun z => -curvature (poly x A B z) (slope A B z) B)
      ((6*B-slope A B u^2)*slope A B u*Real.exp (-poly x A B u)) u := by
  convert ((((slope_deriv A B u).pow 2).const_sub (2*B)).mul (heat_deriv x A B u)).neg using 1
  ring

theorem central_heat (ht : 0 ≤ t) (hb : 0 ≤ B)
    (hu : B ≤ 256*t) (h : ∀ u, 0 ≤ poly x A B u) :
    |centered x A B - curvature x A B| ≤ 196608*t*Real.sqrt t := by
  have hh (u : ℝ) : |(6*B-slope A B u^2)*slope A B u*Real.exp (-poly x A B u)| ≤
      196608*t*Real.sqrt t := by
    refine third_bound ht (h u) hb hu (discriminant ?_)
    intro z
    convert h (u+z) using 1
    unfold poly slope
    ring
  have he := central (heat_deriv x A B) (heat_second x A B) (heat_third x A B) hh
  simp only [poly,slope,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),
    one_pow,mul_one,mul_neg_one,neg_one_sq,← sub_eq_add_neg] at he
  rw [← abs_neg]
  convert he using 2
  unfold centered
  ring

end Critical.TwoLoop.Return.Difference
