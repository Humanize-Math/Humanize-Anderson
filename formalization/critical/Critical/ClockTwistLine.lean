import Critical.ClockTwistForward
import Mathlib.Algebra.QuadraticDiscriminant

/-! Uniform fourth difference estimates along reciprocal lattice lines. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}

namespace Twist





theorem line_fourth {b a c : ℝ} (hb : 0 ≤ b)
    (h : ∀ x : ℝ, 0 ≤ b*(x*x)+a*x+c) :
    let f := fun x => Real.exp (-(b*(x*x)+a*x+c))
    |f 2 + f (-2) - 4*(f 1+f (-1)) + 6*f 0| ≤ 200*b^2 := by
  intro f
  let D (x : ℝ) := 2*b*x+a
  have hd (x) : HasDerivAt D (2*b) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (2*b)).add_const a)
  have he (x) : HasDerivAt f (-D x*f x) x := by
    have hh := hasDerivAt_id' x
    convert (((((hh.mul hh).const_mul b).add (hh.const_mul a)).add_const c).neg.exp) using 1
    unfold D f
    ring
  have h₂ (x) : HasDerivAt (fun x => -D x*f x) ((D x^2-2*b)*f x) x := by
    convert (hd x).neg.mul (he x) using 1
    ring
  have h₃ (x) : HasDerivAt (fun x => (D x^2-2*b)*f x) ((6*b*D x-D x^3)*f x) x := by
    convert (((hd x).pow 2).sub_const (2*b)).mul (he x) using 1
    push_cast
    ring
  have h₄ (x) : HasDerivAt (fun x => (6*b*D x-D x^3)*f x) ((D x^4-12*b*D x^2+12*b^2)*f x) x := by
    convert (((hd x).const_mul (6*b)).sub ((hd x).pow 3)).mul (he x) using 1
    push_cast
    ring
  apply fourth_bound he h₂ h₃ h₄
  intro x
  apply gaussian_price (h x) hb
  have hz := discrim_le_zero h
  unfold discrim at hz
  unfold D
  linarith only [hz]

def diff (F : Grid 4 → ℝ) (k m : Grid 4) :=
  F (k+m)+F (k-m)-2*F k

def fourth (F : Grid 4 → ℝ) (k m : Grid 4) :=
  diff F k (m+m)-4*diff F k m

theorem heat_fourth (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i) (ht : 0 < t)
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (k m : Grid 4) :
    |fourth (gauss G t q) k m| ≤ 200*arg G t m^2 := by
  let a := q*cross G t k m
  let b := q*arg G t m
  let c := q*arg G t k
  let f (x : ℝ) := Real.exp (-(b*(x*x)+a*x+c))
  have hm := arg_nonneg hG ht m
  have hb : 0 ≤ b := mul_nonneg hq.1 hm
  have hp (x : ℝ) : b*(x*x)+a*x+c =
      q*t*matrixForm G (x • periodicFrequency 1 m + periodicFrequency 1 k) := by
    rw [polar hs]
    unfold b a c cross arg
    ring
  have hh (x : ℝ) : 0 ≤ b*(x*x)+a*x+c := by
    rw [hp]
    exact mul_nonneg (mul_nonneg hq.1 ht.le) (form_nonneg hG _)
  have he (x : ℝ) (l : Grid 4)
      (hl : periodicFrequency 1 l = x • periodicFrequency 1 m + periodicFrequency 1 k) :
      gauss G t q l = f x := by
    unfold f
    rw [gauss,arg,hl,hp]
    congr 1
    ring
  have h₀ : gauss G t q k = f 0 := he 0 _ (by simp)
  have h₁ : gauss G t q (k+m) = f 1 := he 1 _ (by
    ext i; simp [periodicFrequency,gridPoint,mul_add,add_comm])
  have h₂ : gauss G t q (k-m) = f (-1) := he (-1) _ (by
    ext i; simp [periodicFrequency,gridPoint]; ring)
  have h₃ : gauss G t q (k+(m+m)) = f 2 := he 2 _ (by
    ext i; simp [periodicFrequency,gridPoint]; ring)
  have h₄ : gauss G t q (k-(m+m)) = f (-2) := he (-2) _ (by
    ext i; simp [periodicFrequency,gridPoint]; ring)
  rw [fourth,diff,diff,h₀,h₁,h₂,h₃,h₄,show f 2+f (-2)-2*f 0-4*(f 1+f (-1)-2*f 0) =
    f 2 + f (-2) - 4*(f 1+f (-1)) + 6*f 0 by ring]
  exact (line_fourth hb hh).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb (mul_le_of_le_one_left hm hq.2) _) (by norm_num))

end Twist
end Critical.TwoLoop.Quadrature
