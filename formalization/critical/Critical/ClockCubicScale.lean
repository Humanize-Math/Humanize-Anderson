import Critical.ClockCubicScalar

/-! Quadrature commutes with the proper-time integration defining the cubic coefficients. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 450000

variable {G D : KineticMatrix} {t d a : ℝ}

structure Range (G : KineticMatrix) (t d : ℝ)  : Prop extends Rule G t d where
  long : t*3 ≤ d^4

def E (G : KineticMatrix) (t a : ℝ) (k : Grid 4) :=
  ∫ v in (0:ℝ)..1, gauss G t (1+(a-1)*v) k

def X (G D : KineticMatrix) (t a : ℝ) (k : Grid 4) :=
  ∫ v in (0:ℝ)..1, v*insertion G D t (1+(a-1)*v) k

theorem E_cont (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    Continuous (fun a => E G t a k) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun a v => gauss G t (1+(a-1)*v) k)
  unfold Function.uncurry gauss
  fun_prop

theorem X_cont (G D : KineticMatrix) (t : ℝ) (k : Grid 4) :
    Continuous (fun a => X G D t a k) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun a v => v*insertion G D t (1+(a-1)*v) k)
  unfold Function.uncurry insertion gauss
  fun_prop

namespace Range
variable (r : Range G t d)
include r

theorem E_dom (ha : 1 ≤ a) (k : Grid 4) (v : ℝ) (hv : v ∈ Icc 0 1) :
    |gauss G t (1+(a-1)*v) k| ≤ gauss G t 1 k := by
  rw [abs_of_pos (show 0 < gauss G t _ k from Real.exp_pos _)]
  exact r.mono (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) hv.1)) k

theorem E_bound (ha : 1 ≤ a) (k : Grid 4) : |E G t a k| ≤ gauss G t 1 k := by
  have he (v : ℝ) (hv : v ∈ uIoc (0:ℝ) 1) :
      ‖gauss G t (1+(a-1)*v) k‖ ≤ gauss G t 1 k := by
    rw [uIoc_of_le zero_le_one] at hv
    rw [Real.norm_eq_abs]
    exact r.E_dom ha k v ⟨hv.1.le,hv.2⟩
  simpa only [Real.norm_eq_abs, sub_zero,abs_one,mul_one,E] using
    intervalIntegral.norm_integral_le_of_norm_le_const he

theorem X_dom (D : KineticMatrix) (ha : 1 ≤ a) (k : Grid 4) (v : ℝ) (hv : v ∈ Icc 0 1) :
    |v*insertion G D t (1+(a-1)*v) k| ≤ |insertion G D t 1 k| := by
  rw [abs_mul,abs_of_nonneg hv.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans ?_
  unfold insertion
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < gauss G t 1 k from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (r.E_dom ha k v hv) (abs_nonneg _)

theorem X_bound (D : KineticMatrix) (ha : 1 ≤ a) (k : Grid 4) :
    |X G D t a k| ≤ |insertion G D t 1 k| := by
  have he (v : ℝ) (hv : v ∈ uIoc (0:ℝ) 1) :
      ‖v*insertion G D t (1+(a-1)*v) k‖ ≤ |insertion G D t 1 k| := by
    rw [uIoc_of_le zero_le_one] at hv
    rw [Real.norm_eq_abs]
    exact r.X_dom D ha k v ⟨hv.1.le,hv.2⟩
  simpa only [Real.norm_eq_abs, sub_zero,abs_one,mul_one,X] using
    intervalIntegral.norm_integral_le_of_norm_le_const he

omit r in
theorem interval {v : ℝ} (ha : 1 ≤ a) (hu : a ≤ 3) (hv : v ∈ Icc 0 1) :
    1 ≤ 1+(a-1)*v ∧ 1+(a-1)*v ≤ 3 := by
  have hh := sub_nonneg.mpr ha
  exact ⟨le_add_of_nonneg_right (mul_nonneg hh hv.1),
    by linarith only [mul_le_of_le_one_right hh hv.2,hu]⟩

theorem E_sum (ha : 1 ≤ a) (hu : a ≤ 3) :
    Approx (wt G t) (E G t a) (κ/a) (2000*d) := by
  have hh := sub_nonneg.mpr ha
  have hc : ContinuousOn (fun v => κ/(1+(a-1)*v)^2) (Icc 0 1) := by
    refine continuousOn_const.div (by fun_prop) fun v hv => ?_
    have := hv.1
    positivity
  have he := r.step
  have h₀ := r.small
  have hx := (pow_le_pow_left₀ he.le h₀ 2).trans (by norm_num : (1/128:ℝ)^2 ≤ 1/4096)
  have hf (v : ℝ) (hv : v ∈ Icc 0 1) :
      Approx (wt G t) (gauss G t (1+(a-1)*v)) (κ/(1+(a-1)*v)^2) (2000*d) := by
    obtain ⟨hl,hr⟩ := interval ha hu hv
    have hp := zero_lt_one.trans_le hl
    have h := calibration r.positive r.wide r.symm r.time hp (sq_pos_of_pos he) hx
      (by rw [← pow_mul]; exact (mul_le_mul_of_nonneg_left hr r.time.le).trans r.long)
    have hk : κ/(1+(a-1)*v)^2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact κ_le.trans (one_le_pow₀ hl)
    exact ⟨gaussian_sum r.positive r.wide r.symm r.time hp,h.trans
      ((mul_le_of_le_one_right (by positivity) hk).trans
        (mul_le_mul_of_nonneg_left (by nlinarith only [he,mul_le_mul_of_nonneg_right h₀ he.le])
          (by norm_num)))⟩
  have hw := Approx.integral (f := fun k v => gauss G t (1+(a-1)*v) k)
    zero_le_one (fun _ => by unfold gauss; fun_prop) hc r.ordinary.summable (r.E_dom ha) hf
  rwa [scalar_exp ha,mul_one] at hw

theorem X_sum (hD : ∀ i j, |D i j| ≤ 2) (hr : ∀ i j, D i j = D j i)
    (ha : 1 ≤ a) (hu : a ≤ 3) :
    Approx (wt G t) (X G D t a) (κ*((G⁻¹*D).trace/4)/a^2) (13000*d) := by
  have hh := sub_nonneg.mpr ha
  have hc : ContinuousOn (fun v => v*(κ*(G⁻¹*D).trace/(2*(1+(a-1)*v)^3))) (Icc 0 1) := by
    refine (continuousOn_id' _).mul (continuousOn_const.div (by fun_prop) fun v hv => ?_)
    have := hv.1
    positivity
  have he := r.step
  have hf (v : ℝ) (hv : v ∈ Icc 0 1) :
      Approx (wt G t) (fun k => v*insertion G D t (1+(a-1)*v) k)
        (v*(κ*(G⁻¹*D).trace/(2*(1+(a-1)*v)^3))) (13000*d) := by
    obtain ⟨hl,hu'⟩ := interval ha hu hv
    have hp := zero_lt_one.trans_le hl
    obtain ⟨hw,h₀⟩ := inserted r.positive r.cube r.symm hD hr he r.small r.time hp
      ((mul_le_mul_of_nonneg_left hu' r.time.le).trans r.long)
    have h : Approx (wt G t) (insertion G D t (1+(a-1)*v))
        (κ*(G⁻¹*D).trace/(2*(1+(a-1)*v)^3)) (13000*d) := by
      refine ⟨hw,h₀.trans (mul_le_of_le_one_right (by positivity) ?_)⟩
      rw [div_le_iff₀ (by positivity),one_mul]
      exact κ_le.trans (one_le_pow₀ hl)
    exact (h.scale v).mono (mul_le_of_le_one_left (by positivity)
      (by rw [abs_of_nonneg hv.1]; exact hv.2))
  have hw := Approx.integral (f := fun k v => v*insertion G D t (1+(a-1)*v) k)
    zero_le_one (fun _ => by unfold insertion gauss; fun_prop) hc
    (r.quadratic hD hr le_rfl (by norm_num)).summable.abs (r.X_dom D ha) hf
  rwa [scalar_insert ha,mul_one] at hw

end Range
end Critical.TwoLoop.Quadrature

