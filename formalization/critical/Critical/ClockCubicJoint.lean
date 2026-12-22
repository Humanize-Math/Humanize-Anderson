import Critical.ClockCubicScale

/-! Quadrature for the ten joined fourth-cumulant heat integrals.
The second momentum is integrated first by the Schur complement. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t d a b c e u w : ℝ}

def pivot (b e u w : ℝ) := 1+b^2*max 0 u+e^2*max 0 w

def outer (a b c e u w : ℝ) :=
  a^2*max 0 u+c^2*max 0 w+(a*e-b*c)^2*max 0 u*max 0 w

def ratio (a b c e u w : ℝ) := 1+outer a b c e u w / pivot b e u w

def joint (a b c e u w : ℝ) := κ/(pivot b e u w)^2 / ratio a b c e u w

def mode (G : KineticMatrix) (t a b c e u w : ℝ) (k : Grid 4) :=
  (1/(pivot b e u w)^2)*E G t (ratio a b c e u w) k

def entry (G : KineticMatrix) (t a b c e : ℝ) (k : Grid 4) :=
  ∫ u in (0:ℝ)..1, ∫ w in (0:ℝ)..1, mode G t a b c e u w k

theorem pivot_ge (b e u w : ℝ) : 1 ≤ pivot b e u w := by
  have hx := le_max_left (0:ℝ) u
  have hy := le_max_left (0:ℝ) w
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg b) hx)).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg e) hy))

theorem ratio_ge (a b c e u w : ℝ) : 1 ≤ ratio a b c e u w := by
  have hx := le_max_left (0:ℝ) u
  have hy := le_max_left (0:ℝ) w
  refine le_add_of_nonneg_right (div_nonneg ?_ (zero_le_one.trans (pivot_ge b e u w)))
  unfold outer
  positivity

theorem ratio_le (ha : a^2 ≤ 1) (hc : c^2 ≤ 1)
    (hu : u ∈ Icc 0 1) (hw : w ∈ Icc 0 1) : ratio a b c e u w ≤ 3 := by
  have hp := zero_lt_one.trans_le (pivot_ge b e u w)
  have he : outer a b c e u w / pivot b e u w ≤ a^2*u+c^2*w := by
    rw [div_le_iff₀ hp]
    simp only [outer,pivot,max_eq_right hu.1,max_eq_right hw.1]
    linarith only [sq_nonneg (a*b*u+c*e*w)]
  unfold ratio
  linarith only [he,mul_le_mul ha hu.2 hu.1 zero_le_one,
    mul_le_mul hc hw.2 hw.1 zero_le_one]

theorem joint_eq (hu : 0 ≤ u) (hw : 0 ≤ w) :
    joint a b c e u w = κ*heat a b c e u w := by
  have hp := zero_lt_one.trans_le (pivot_ge b e u w)
  have he : pivot b e u w * ratio a b c e u w =
      1+(a^2+b^2)*u+(c^2+e^2)*w+(a*e-b*c)^2*u*w := by
    rw [ratio,mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
    simp only [pivot,outer,max_eq_right hu,max_eq_right hw]
    ring
  rw [joint,heat,← he]
  rw [show 1+b^2*u+e^2*w = pivot b e u w by simp [pivot,max_eq_right hu,max_eq_right hw]]
  have := zero_lt_one.trans_le (ratio_ge a b c e u w)
  field_simp
  left
  ring

theorem joint_cont (a b c e : ℝ) :
    Continuous (fun p : ℝ × ℝ => joint a b c e p.1 p.2) := by
  refine Continuous.div ?_ ?_ (fun p => (zero_lt_one.trans_le
    (ratio_ge a b c e p.1 p.2)).ne')
  · refine Continuous.div continuous_const ?_ (fun p =>
      (sq_pos_of_pos (zero_lt_one.trans_le (pivot_ge b e p.1 p.2))).ne')
    unfold pivot; fun_prop
  · refine continuous_const.add (Continuous.div ?_ ?_ (fun p =>
      (zero_lt_one.trans_le (pivot_ge b e p.1 p.2)).ne'))
    · unfold outer; fun_prop
    · unfold pivot; fun_prop

theorem mode_cont (G : KineticMatrix) (t a b c e : ℝ) (k : Grid 4) :
    Continuous (fun p : ℝ × ℝ => mode G t a b c e p.1 p.2 k) := by
  refine Continuous.mul ?_ ((E_cont G t k).comp ?_)
  · refine Continuous.div continuous_const ?_ (fun p =>
      (sq_pos_of_pos (zero_lt_one.trans_le (pivot_ge b e p.1 p.2))).ne')
    unfold pivot; fun_prop
  · refine continuous_const.add (Continuous.div ?_ ?_ (fun p =>
      (zero_lt_one.trans_le (pivot_ge b e p.1 p.2)).ne'))
    · unfold outer; fun_prop
    · unfold pivot; fun_prop

namespace Range
variable (r : Range G t d)
include r

theorem mode_bound (a b c e u w : ℝ) (k : Grid 4) :
    |mode G t a b c e u w k| ≤ gauss G t 1 k := by
  have hh := pivot_ge b e u w
  have hp := zero_lt_one.trans_le hh
  rw [mode,abs_mul,abs_of_pos (by positivity : 0 < 1/(pivot b e u w)^2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).mpr
    (one_le_pow₀ hh))).trans (r.E_bound (ratio_ge a b c e u w) k)

theorem mode_sum (ha : a^2 ≤ 1) (hc : c^2 ≤ 1)
    (hu : u ∈ Icc 0 1) (hw : w ∈ Icc 0 1) :
    Approx (wt G t) (mode G t a b c e u w) (joint a b c e u w) (2000*d) := by
  have hh := pivot_ge b e u w
  have hp := zero_lt_one.trans_le hh
  have he := r.E_sum (ratio_ge a b c e u w) (ratio_le ha hc hu hw)
  have hd := r.step
  rw [show joint a b c e u w =
    1/(pivot b e u w)^2*(κ/ratio a b c e u w) by unfold joint; ring]
  refine (he.scale _).mono (mul_le_of_le_one_left (by positivity) ?_)
  rw [abs_of_pos (by positivity : 0 < 1/(pivot b e u w)^2)]
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ hh)


theorem row_bound (a b c e u : ℝ) (k : Grid 4) :
    |∫ w in (0:ℝ)..1, mode G t a b c e u w k| ≤ gauss G t 1 k := by
  have he (w : ℝ) (_hw : w ∈ uIoc (0:ℝ) 1) :
      ‖mode G t a b c e u w k‖ ≤ gauss G t 1 k := by
    rw [Real.norm_eq_abs]
    exact r.mode_bound a b c e u w k
  simpa only [Real.norm_eq_abs, sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const he

theorem row_sum (ha : a^2 ≤ 1) (hc : c^2 ≤ 1) (hu : u ∈ Icc 0 1) :
    Approx (wt G t) (fun k => ∫ w in (0:ℝ)..1, mode G t a b c e u w k)
      (∫ w in (0:ℝ)..1, joint a b c e u w) (2000*d) := by
  have hh : Continuous (fun w : ℝ => (u,w)) := continuous_const.prodMk continuous_id'
  have he := Approx.integral (f := fun k w => mode G t a b c e u w k) zero_le_one
    (fun k => (mode_cont G t a b c e k).comp hh)
    ((joint_cont a b c e).comp hh).continuousOn r.ordinary.summable
    (fun k w _ => r.mode_bound a b c e u w k) (fun _ hw => r.mode_sum ha hc hu hw)
  rwa [mul_one] at he

theorem entry_sum (ha : a^2 ≤ 1) (hc : c^2 ≤ 1) :
    Approx (wt G t) (entry G t a b c e) (κ*TwoLoop.cell a b c e) (2000*d) := by
  have hc' (k : Grid 4) : Continuous (fun u => ∫ w in (0:ℝ)..1, mode G t a b c e u w k) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u w => mode G t a b c e u w k) (mode_cont G t a b c e k) _ _
  have hh : Continuous (fun u => ∫ w in (0:ℝ)..1, joint a b c e u w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := joint a b c e) (joint_cont a b c e) _ _
  have he := Approx.integral zero_le_one hc' hh.continuousOn r.ordinary.summable
    (fun k u _ => r.row_bound a b c e u k) (fun _ hu => r.row_sum ha hc hu)
  have heq : (∫ u in (0:ℝ)..1, ∫ w in (0:ℝ)..1, joint a b c e u w) =
      κ*TwoLoop.cell a b c e := by
    rw [TwoLoop.cell,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro w hw
    rw [uIcc_of_le zero_le_one] at hu hw
    exact joint_eq hu.1 hw.1
  rwa [mul_one,heq] at he

end Range
end Critical.TwoLoop.Quadrature

