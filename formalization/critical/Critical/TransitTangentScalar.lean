import Critical.TransitLensHeat

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentScalarInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


variable {x y z u d θ δ K : ℝ}

private theorem first (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp x]

theorem second (hu : 0 ≤ u) (hx : u ≤ 2*x) :
    u^2 * Real.exp (-x) ≤ 16 := by
  have he : u * Real.exp (-(x/2)) ≤ 4 := by
    linarith only [first (x/2),mul_le_mul_of_nonneg_right hx (Real.exp_pos (-(x/2))).le]
  have hh := pow_le_pow_left₀ (mul_nonneg hu (Real.exp_pos _).le) he 2
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,show -(x/2) + -(x/2) = -x by ring] at hh
  exact hh.trans_eq (by norm_num)

private theorem delta (x y : ℝ) :
    Real.exp (-x) - Real.exp (-y) ≤ (y-x)*Real.exp (-x) := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,show x-y + -x = -y by ring] at hh
  linarith only [hh]

theorem heat_velocity_bound (hx : u ≤ 2*x) (hK : 0 ≤ K) (hδ : |δ| ≤ 4*K*u) :
    |δ*Real.exp (-x)| ≤ 8*K := by
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right hδ (Real.exp_pos _).le).trans ?_
  have h : u * Real.exp (-x) ≤ 2 := by
    linarith only [first x,mul_le_mul_of_nonneg_right hx (Real.exp_pos (-x)).le]
  rw [mul_assoc (4*K) u]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

private theorem upper (hu : 0 ≤ u) (hx : u ≤ 2*x) (hd : 0 ≤ d)
    (h : |x-z| ≤ 4*d*u) :
    u*(Real.exp (-x)-Real.exp (-z)) ≤ 64*d := by
  have hh := (abs_le.mp h).1
  have he : z-x ≤ 4*d*u := by linarith only [hh]
  refine (mul_le_mul_of_nonneg_left ((delta x z).trans (mul_le_mul_of_nonneg_right
    he (Real.exp_pos _).le)) hu).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (second hu hx) hd]

theorem delta_velocity (hu : 0 ≤ u) (hx : u ≤ 2*x) (hz : u ≤ 2*z) (hd : 0 ≤ d)
    (h : |x-z| ≤ 4*d*u) (hK : 0 ≤ K) (hδ : |δ| ≤ 4*K*u) :
    |δ*(Real.exp (-x)-Real.exp (-z))| ≤ 256*K*d := by
  have hh : u*|Real.exp (-x)-Real.exp (-z)| ≤ 64*d := by
    rw [← abs_of_nonneg hu,← abs_mul]
    refine abs_le.mpr ⟨?_,upper hu hx hd h⟩
    rw [abs_sub_comm] at h
    linarith only [upper hu hz hd h]
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hδ (abs_nonneg _)).trans ?_
  rw [mul_assoc (4*K) u]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

theorem heat_slope (hu : 0 ≤ u) (hx : u ≤ 2*x) (hy : u ≤ 2*y) (hz : u ≤ 2*z)
    (hd : 0 ≤ d) (h₁ : |x-z| ≤ 4*d*u) (h₂ : |y-z| ≤ 4*d*u)
    (hK : 0 ≤ K) (hδ : |δ| ≤ 4*K*u) (he : y-x = θ*δ) (hθ : θ ≠ 0) :
    |θ⁻¹*(Real.exp (-x)-Real.exp (-y)) - δ*Real.exp (-z)| ≤ 256*K*d := by
  have ht : |Real.exp (-x)-Real.exp (-y) - θ*(δ*Real.exp (-z))| ≤
      |θ| * (256*K*d) := by
    have hu' := abs_le.mp ((show |θ*(δ*(Real.exp (-x)-Real.exp (-z)))| ≤
        |θ| * (256*K*d) by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (delta_velocity hu hx hz hd h₁ hK hδ) (abs_nonneg _)))
    have hl' := abs_le.mp ((show |θ*(δ*(Real.exp (-y)-Real.exp (-z)))| ≤
        |θ| * (256*K*d) by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (delta_velocity hu hy hz hd h₂ hK hδ) (abs_nonneg _)))
    have hr := delta x y
    have hl := delta y x
    rw [he] at hr
    rw [show x-y = -(θ*δ) by linarith only [he]] at hl
    exact abs_le.mpr ⟨by linarith only [hl,hl'.1],by linarith only [hr,hu'.2]⟩
  rw [← inv_mul_cancel_left₀ hθ (δ*Real.exp (-z)),← mul_sub,abs_mul,abs_inv,
    inv_mul_le_iff₀ (abs_pos.mpr hθ)]
  exact ht

end Critical.Shield.Method.Vary.Lens
