import Critical.PoissonMean
import Critical.PoissonPower

/-! The scalar fractional and first moment estimates of qave.
Only the boundary segment needs the exponential cutoff bound. -/
noncomputable section
namespace Critical.Poisson
open Complex MeasureTheory Set
open scoped Real
set_option maxHeartbeats 450000

variable {F : ℂ → ℂ} {n g : ℝ}

theorem continuous_real (hc : ContinuousOn F {z : ℂ | 0 ≤ z.im}) :
    Continuous (fun x : ℝ => F (x:ℂ)) :=
  hc.comp_continuous Complex.continuous_ofReal (fun x => (Complex.ofReal_im x).ge)

theorem fractional (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hp : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (F z).im)
    (hn : 1 < n) (hg : 0 < g) (hi : ‖F I‖ ≤ 1/g) :
    (∫ x in (-1)..1, ‖F (x:ℂ)‖^(1-1/n)) ≤ 4*π*n*(1/g)^(1-1/n) := by
  let G := positivePart n g F
  have hn' := zero_lt_one.trans hn
  have hg₀ (z : ℂ) (hz : 0 < z.im) : 0 ≤ (G z).re :=
    le_trans (by positivity) (part_lower hn hg (hp z hz.le))
  have hg₁ := part_cont hc hp n hg
  have hm := mean (part_diff hd hp n hg) hg₁ hg₀
  have hl : Continuous (fun x : ℝ => (1/n)*‖F (x:ℂ)‖^exponent n) :=
    continuous_const.mul ((continuous_real hc).norm.rpow_const (fun _ => Or.inr (exponent_pos hn).le))
  have hu : Continuous (fun x : ℝ => (G (x:ℂ)).re) :=
    Complex.continuous_re.comp (continuous_real hg₁)
  have he := (intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (hl.intervalIntegrable _ _) (hu.intervalIntegrable _ _)
    (fun x _ => part_lower hn hg (hp x (Complex.ofReal_im x).ge))).trans hm
  rw [intervalIntegral.integral_const_mul,one_div,inv_mul_le_iff₀ hn'] at he
  refine he.trans ?_
  calc
    _ ≤ n*(2*π*(2*(1/g)^exponent n)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (part_upper hn hg hi) (by positivity)) hn'.le
    _ = _ := by unfold exponent; ring

theorem interpolate {x : ℝ} (hn : 1 < n) (hx : 0 ≤ x) (hb : x ≤ Real.exp (5*n)) :
    x ≤ Real.exp 5*x^exponent n := by
  have hn' := zero_lt_one.trans hn
  have hh : x^(1/n) ≤ Real.exp 5 :=
    (Real.rpow_le_rpow hx hb (by positivity : 0 ≤ 1/n)).trans_eq (by
      rw [← Real.exp_mul,show 5*n*(1/n) = 5 by field_simp])
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hx (exponent n)))
  rw [← Real.rpow_add_of_nonneg hx (by positivity) (exponent_pos hn).le,
    show 1/n+exponent n = 1 by unfold exponent; ring,Real.rpow_one]

theorem first_moment (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hp : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (F z).im)
    (hn : 1 < n) (hg : 0 < g) (hi : ‖F I‖ ≤ 1/g) (h₁ : g ≤ 1)
    (hb : ∀ x : ℝ, x ∈ Icc (-1:ℝ) 1 → ‖F (x:ℂ)‖ ≤ Real.exp (5*n)) :
    (∫ x in (-1)..1, ‖F (x:ℂ)‖) ≤ 4*π*Real.exp 5*n/g := by
  have hn' := zero_lt_one.trans hn
  have hl := (continuous_real hc).norm
  have hu : Continuous (fun x : ℝ => Real.exp 5*‖F (x:ℂ)‖^exponent n) :=
    continuous_const.mul (hl.rpow_const (fun _ => Or.inr (exponent_pos hn).le))
  refine (intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (hl.intervalIntegrable _ _) (hu.intervalIntegrable _ _)
    (fun x hx => interpolate hn (norm_nonneg _) (hb x hx))).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have h₀ : 1 ≤ 1/g := (one_le_div hg).mpr h₁
  have he : (1/g)^exponent n ≤ 1/g :=
    (Real.rpow_le_rpow_of_exponent_le h₀ (exponent_le hn)).trans_eq (Real.rpow_one _)
  have hf := (fractional hd hc hp hn hg hi).trans
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*π*n))
  exact (mul_le_mul_of_nonneg_left hf (Real.exp_pos 5).le).trans_eq (by ring)

theorem at_i {z : ℂ} {g r : ℝ} (hg : 0 < g) (ha : g * r^2 ≤ z.im) (hb : ‖z‖ ≤ r) :
    ‖z‖ ≤ 1/g := by
  refine hb.trans ((le_div_iff₀ hg).mpr ?_)
  have hr : 0 ≤ r := (norm_nonneg _).trans hb
  rcases hr.eq_or_lt with he|hr'
  · rw [← he,zero_mul]
    exact zero_le_one
  exact le_of_mul_le_mul_left (by
    rw [mul_one,show r*(r*g) = g*r^2 by ring]
    exact ha.trans ((Complex.im_le_norm z).trans hb)) hr'

theorem first_moment_Icc (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hp : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (F z).im)
    (hn : 1 < n) (hg : 0 < g) (hi : ‖F I‖ ≤ 1/g) (h₁ : g ≤ 1)
    (hb : ∀ x : ℝ, x ∈ Icc (-1:ℝ) 1 → ‖F (x:ℂ)‖ ≤ Real.exp (5*n)) :
    (∫ x : ℝ in Icc (-1:ℝ) 1, ‖F (x:ℂ)‖) ≤ 4*π*Real.exp 5*n/g := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact first_moment hd hc hp hn hg hi h₁ hb

end Critical.Poisson

