import Critical.LoopPerturb

/-! A uniform perturbation estimate for the Gaussian Hessian.
The main bound depends only on the unperturbed directional energy. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}

theorem one_side (hx : x ≤ z) (hu : |y-x| ≤ r) :
    Real.exp x - Real.exp y ≤ r*Real.exp z := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at hh
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp hu).1 (Real.exp_pos x).le
  have hz := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) ((abs_nonneg _).trans hu)
  linarith only [hh,hl,hz]

theorem half_envelope (hy : 0 ≤ y) :
    (1+y)^2 * Real.exp (-(y/2)) ≤ 16 := by
  have hh : (1+y)^2 ≤ 4*(1+y/2)^2 := by nlinarith only [hy]
  linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(y/2))).le,
    envelope (show 0 ≤ y/2 by positivity)]

theorem Near.gaussian (h : Near η x A B y a b) :
    |Real.exp (-x) - Real.exp (-y)| ≤ 4*η*y*Real.exp (-(y/2)) := by
  have h₀ := h.origin.1
  have h₁ := h.origin.2
  rw [abs_le]
  constructor
  · have hh := one_side (x := -y) (y := -x) (z := -(y/2)) (r := 4*η*y)
      (by linarith only [h₀]) (by rw [neg_sub_neg,abs_sub_comm];exact h₁)
    linarith only [hh]
  exact one_side (by linarith only [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_right h.small h₀])
    (by rw [neg_sub_neg];exact h₁)

theorem Near.curvature_cost (h : Near η x A B y a b) :
    |curvature x A B - curvature y a b| ≤ 1280*η*b := by
  have hy := h.origin.1
  have hb := h.dir
  have he := h.scale
  have hc : |2*B-A^2-(2*b-a^2)| ≤ 64*η*b*(1+y)^2 := by
    have hu := mul_le_mul_of_nonneg_left (show 1+y ≤ (1+y)^2 by nlinarith only [hy])
      (show 0 ≤ 64*η*b by positivity)
    rw [abs_le]
    constructor <;> linarith only [hu,abs_le.mp h.square,abs_le.mp h.quadratic,mul_nonneg he hb]
  have hl : |2*b-a^2| ≤ 4*b*(1+y) := by
    have ha := discriminant (x := y) (A := a) (B := b) h.free
    rw [abs_le]
    constructor <;> linarith only [ha,sq_nonneg a,hb,mul_nonneg hb hy]
  have hm : Real.exp (-x) ≤ Real.exp (-(y/2)) :=
    Real.exp_le_exp.mpr (by linarith only [(abs_le.mp h.origin.2).1,
      mul_le_mul_of_nonneg_right h.small hy])
  have hp := mul_le_mul hc hm (Real.exp_pos _).le (by positivity)
  have hq := mul_le_mul hl h.gaussian (abs_nonneg _) (by positivity)
  unfold curvature
  refine (abs_sub_le _ ((2*b-a^2)*Real.exp (-x)) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hs := mul_le_mul_of_nonneg_left (half_envelope hy)
    (show 0 ≤ 80*η*b by positivity)
  linarith only [hp,hq,hs,show 0 ≤ η*b*(1+y)*Real.exp (-(y/2)) by positivity]

end Critical.TwoLoop.Return.Difference
