import PAM4D.Heat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Directional second derivatives of Gaussian heat kernels

The Euclidean estimates hold in the fixed dimension of a relative
endpoint profile before periodization.
-/

open MeasureTheory Set
open scoped BigOperators Interval

noncomputable section

namespace PAM4D

variable {n : ℕ}

/-- Euclidean pairing in coordinates. -/
def heatDot (x y : Coordinates n) : ℝ := ∑ j : Fin n, x j * y j

theorem heatDot_sq_le (x y : Coordinates n) :
    heatDot x y ^ 2 ≤ squareSum x * squareSum y :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private theorem heatDot_line (x y : Coordinates n) (u : ℝ) :
    heatDot (x + u • y) y = heatDot x y + u * squareSum y := by
  simp only [heatDot, squareSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem squareSum_line (x y : Coordinates n) (u : ℝ) :
    squareSum (x + u • y) = squareSum x + 2 * u * heatDot x y + u ^ 2 * squareSum y := by
  simp only [squareSum, heatDot, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem squareSum_line_hasDerivAt (x y : Coordinates n) (u : ℝ) :
    HasDerivAt (fun v ↦ squareSum (x + v • y)) (2 * heatDot (x + u • y) y) u := by
  simp only [squareSum_line, heatDot_line]
  convert (((hasDerivAt_id u).const_mul 2).mul_const (heatDot x y))
      |>.const_add (squareSum x) |>.add (((hasDerivAt_id u).pow 2).mul_const (squareSum y)) using 1
  simp only [id_eq]
  ring

/-- The first directional derivative of the Gaussian exponentiated
quadratic is again its density multiplied by a linear score. -/
theorem gaussianProfile_line_hasDerivAt (a : ℝ) (x y : Coordinates n) (u : ℝ) :
    HasDerivAt (fun v ↦ gaussianProfile a (x + v • y))
      ((-2 * a * heatDot (x + u • y) y) * gaussianProfile a (x + u • y)) u := by
  convert ((squareSum_line_hasDerivAt x y u).const_mul (-a)).exp using 1
  simp only [gaussianProfile]
  ring

/-- The second directional derivative of the Gaussian along a line. -/
theorem gaussianProfile_line_second_hasDerivAt (a : ℝ) (x y : Coordinates n) (u : ℝ) :
    HasDerivAt (fun v ↦ deriv (fun s ↦ gaussianProfile a (x + s • y)) v)
      ((4 * a ^ 2 * heatDot (x + u • y) y ^ 2 - 2 * a * squareSum y) *
        gaussianProfile a (x + u • y)) u := by
  simp_rw [(gaussianProfile_line_hasDerivAt a x y _).deriv]
  have hl : HasDerivAt (fun v ↦ heatDot (x + v • y) y) (squareSum y) u := by
    simp only [heatDot_line]
    simpa only [one_mul, id_eq] using (((hasDerivAt_id u).mul_const (squareSum y)).const_add (heatDot x y))
  convert (hl.const_mul (-2 * a)).mul (gaussianProfile_line_hasDerivAt a x y u) using 1
  ring

/-- Directional curvature is bounded by the Gaussian at a doubled heat
scale. The cost of the direction is its squared length. -/
theorem gaussianProfile_second_norm_le {a : ℝ} (ha : 0 < a) (x y : Coordinates n) :
    |(4 * a ^ 2 * heatDot x y ^ 2 - 2 * a * squareSum y) * gaussianProfile a x| ≤
      10 * a * squareSum y * gaussianProfile (a / 2) x := by
  have hx := squareSum_nonneg x
  have hy := squareSum_nonneg y
  let q := a * squareSum x / 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hs : q ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
  have he : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  have hqexp : q * Real.exp (-q) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-q)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hp : |4 * a ^ 2 * heatDot x y ^ 2 - 2 * a * squareSum y| ≤
      (8 * q + 2) * (a * squareSum y) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 4 * a ^ 2 * heatDot x y ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ 2 * a * squareSum y)]
    have h := mul_le_mul_of_nonneg_left (heatDot_sq_le x y) (by positivity : 0 ≤ 4 * a ^ 2)
    dsimp [q]
    linarith only [h, show (8 * (a * squareSum x / 2) + 2) * (a * squareSum y) =
      4 * a ^ 2 * (squareSum x * squareSum y) + 2 * a * squareSum y by ring]
  have hGaussian : gaussianProfile a x = Real.exp (-q) * gaussianProfile (a / 2) x := by
    rw [gaussianProfile, gaussianProfile, ← Real.exp_add]
    dsimp [q]
    congr 1
    ring
  have hcoef : (8 * q + 2) * Real.exp (-q) ≤ 10 := by
    linarith only [hqexp, he, show (8 * q + 2) * Real.exp (-q) =
      8 * (q * Real.exp (-q)) + 2 * Real.exp (-q) by ring]
  rw [abs_mul, abs_of_nonneg (show 0 ≤ gaussianProfile a x from (Real.exp_pos _).le)]
  calc
    _ ≤ (8 * q + 2) * (a * squareSum y) * gaussianProfile a x :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = ((8 * q + 2) * Real.exp (-q)) * (a * squareSum y * gaussianProfile (a / 2) x) := by
      rw [hGaussian]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcoef (by
      exact mul_nonneg (mul_nonneg ha.le hy) (Real.exp_pos _).le)).trans_eq (by ring)

private theorem gaussianProfile_line_remainder (a : ℝ) (x y : Coordinates n) :
    gaussianProfile a (x + y) - gaussianProfile a x -
      (-2 * a * heatDot x y) * gaussianProfile a x =
      ∫ u in (0 : ℝ)..1, (1 - u) *
        ((4 * a ^ 2 * heatDot (x + u • y) y ^ 2 - 2 * a * squareSum y) *
          gaussianProfile a (x + u • y)) := by
  let f (u : ℝ) := gaussianProfile a (x + u • y)
  let D (u : ℝ) := (4 * a ^ 2 * heatDot (x + u • y) y ^ 2 - 2 * a * squareSum y) * f u
  let F (u : ℝ) := f u + (1 - u) * deriv f u
  have hD (u : ℝ) : HasDerivAt F ((1 - u) * D u) u := by
    have h₁ := (gaussianProfile_line_hasDerivAt a x y u)
    have h₂ : HasDerivAt (deriv f) (D u) u := gaussianProfile_line_second_hasDerivAt a x y u
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
      simpa only [zero_sub] using (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    convert h₁.add (hlin.mul h₂) using 1
    change (1 - u) * D u = _ + (-1 * deriv f u + (1 - u) * D u)
    rw [show deriv f u = _ from h₁.deriv]
    ring
  have hcont : Continuous (fun u ↦ (1 - u) * D u) := by
    simp only [D, f, gaussianProfile, heatDot_line, squareSum_line]
    fun_prop
  have hFTC : (∫ u in (0 : ℝ)..1, (1 - u) * D u) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hD u) (hcont.intervalIntegrable _ _)
  change _ = ∫ u in (0 : ℝ)..1, (1 - u) * D u
  rw [hFTC]
  simp only [F, f, sub_self, zero_mul, add_zero, one_smul, sub_zero, one_mul,
    (gaussianProfile_line_hasDerivAt a x y 0).deriv, zero_smul]
  ring

private theorem gaussianProfile_shift_half_le {a : ℝ} (ha : 0 < a) (x y : Coordinates n)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    gaussianProfile (a / 2) (x + u • y) ≤
      Real.exp (a / 2 * squareSum y) * gaussianProfile (a / 4) x := by
  have hs : squareSum x ≤ 2 * squareSum (x + u • y) + 2 * u ^ 2 * squareSum y := by
    simp only [squareSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    nlinarith only [sq_nonneg (x j + 2 * (u * y j))]
  have huSq : u ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hu.1 hu.2 2
  have hS := mul_le_mul_of_nonneg_right huSq (squareSum_nonneg y)
  rw [gaussianProfile, gaussianProfile, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (show squareSum x ≤
    2 * squareSum (x + u • y) + 2 * squareSum y by linarith only [hs, hS]) (by positivity : 0 ≤ a / 4)
  linarith only [h]

private theorem gaussianProfile_oneSided_remainder_bound {a : ℝ} (ha : 0 < a)
    (x y : Coordinates n) :
    |gaussianProfile a (x + y) - gaussianProfile a x -
        (-2 * a * heatDot x y) * gaussianProfile a x| ≤
      10 * a * squareSum y * (Real.exp (a / 2 * squareSum y) * gaussianProfile (a / 4) x) := by
  let d (u : ℝ) := (4 * a ^ 2 * heatDot (x + u • y) y ^ 2 - 2 * a * squareSum y) *
    gaussianProfile a (x + u • y)
  let B := 10 * a * squareSum y * (Real.exp (a / 2 * squareSum y) * gaussianProfile (a / 4) x)
  rw [gaussianProfile_line_remainder]
  change |∫ u in (0 : ℝ)..1, (1 - u) * d u| ≤ B
  have h : ∀ u ∈ Icc (0 : ℝ) 1, ‖(1 - u) * d u‖ ≤ B := by
    intro u hu
    have hbound : |d u| ≤ B :=
      (gaussianProfile_second_norm_le ha (x + u • y) y).trans
        (mul_le_mul_of_nonneg_left (gaussianProfile_shift_half_le ha x y hu)
          (mul_nonneg (by positivity) (squareSum_nonneg y)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact (mul_le_mul_of_nonneg_right (sub_le_self 1 hu.1) (abs_nonneg _)).trans
      (by rw [one_mul]; exact hbound)
  have h' : ∀ u ∈ uIoc (0 : ℝ) 1, ‖(1 - u) * d u‖ ≤ B := by
    rw [uIoc_of_le zero_le_one]
    exact fun u hu ↦ h u (Ioc_subset_Icc_self hu)
  simpa only [← Real.norm_eq_abs, sub_zero, norm_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const h'

/-- Pointwise centered second difference of the Gaussian, dominated by a
Gaussian at a larger heat scale. For a shift within the heat radius the
extra exponential factor is uniformly bounded. -/
theorem gaussianProfile_secondDifference_le {a : ℝ} (ha : 0 < a) (x y : Coordinates n) :
    |gaussianProfile a (x - y) + gaussianProfile a (x + y) - 2 * gaussianProfile a x| ≤
      20 * a * squareSum y * (Real.exp (a / 2 * squareSum y) * gaussianProfile (a / 4) x) := by
  let r (z : Coordinates n) := gaussianProfile a (x + z) - gaussianProfile a x -
    (-2 * a * heatDot x z) * gaussianProfile a x
  have hn : heatDot x (-y) = - heatDot x y := by
    simp only [heatDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hs : squareSum (-y) = squareSum y := by
    simp only [squareSum, Pi.neg_apply, neg_sq]
  have heq : gaussianProfile a (x - y) + gaussianProfile a (x + y) - 2 * gaussianProfile a x =
      r (-y) + r y := by
    simp only [r, hn, sub_eq_add_neg]
    ring
  rw [heq]
  have h₁ := gaussianProfile_oneSided_remainder_bound ha x (-y)
  have h₂ := gaussianProfile_oneSided_remainder_bound ha x y
  rw [hs] at h₁
  exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

end PAM4D
