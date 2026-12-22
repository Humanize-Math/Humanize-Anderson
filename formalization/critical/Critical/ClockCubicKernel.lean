import Critical.ClockCubicScale

/-! Integrated heat legs and the logarithmic covariance profile inside a cubic contraction. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 450000
variable {G D : KineticMatrix} {t d a q : ℝ}

def K (G : KineticMatrix) (t a : ℝ) (k : Grid 4) :=
  ∫ u in (0:ℝ)..1, E G t (a+u) k

def XK (G D : KineticMatrix) (t a : ℝ) (k : Grid 4) :=
  ∫ u in (0:ℝ)..1, X G D t (a+u) k

def logSlice (G : KineticMatrix) (t a : ℝ) (k : Grid 4) (q : ℝ) :=
  ∫ s in (0:ℝ)..(1/2), (q-1)*X G G t (a+s*q) k

def J (G : KineticMatrix) (t a : ℝ) (k : Grid 4) :=
  ∫ q in (0:ℝ)..1, logSlice G t a k q

theorem logSlice_cont (G : KineticMatrix) (t a : ℝ) (k : Grid 4) :
    Continuous (logSlice G t a k) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun q s => (q-1)*X G G t (a+s*q) k)
  exact (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1-1)).mul
    ((X_cont G G t k).comp (by fun_prop : Continuous (fun p : ℝ × ℝ => a+p.2*p.1)))

namespace Range
variable (r : Range G t d)
include r

theorem K_sum (ha : 1 ≤ a) (hu : a ≤ 2) :
    Approx (wt G t) (K G t a) (κ*Real.log (1+1/a)) (2000*d) := by
  have hp := zero_lt_one.trans_le ha
  have hc : ContinuousOn (fun u => κ/(a+u)) (Icc 0 1) := by
    refine continuousOn_const.div (by fun_prop) fun u hv => ?_
    have := hv.1
    positivity
  have he := Approx.integral (f := fun k u => E G t (a+u) k) zero_le_one
    (fun k => (E_cont G t k).comp (continuous_const.add continuous_id')) hc
    r.ordinary.summable
    (fun k _ hv => r.E_bound (ha.trans (le_add_of_nonneg_right hv.1)) k)
    (fun _ hv => r.E_sum (ha.trans (le_add_of_nonneg_right hv.1))
      (by linarith only [hu,hv.2]))
  rwa [scalar_k ha,mul_one] at he

theorem XK_sum (hD : ∀ i j, |D i j| ≤ 2) (hr : ∀ i j, D i j = D j i)
    (ha : 1 ≤ a) (hu : a ≤ 2) :
    Approx (wt G t) (XK G D t a)
      (κ*((G⁻¹*D).trace/4)*(1/a-1/(a+1))) (13000*d) := by
  have hp := zero_lt_one.trans_le ha
  have hc : ContinuousOn (fun u => κ*((G⁻¹*D).trace/4)/(a+u)^2) (Icc 0 1) := by
    refine continuousOn_const.div (by fun_prop) fun u hv => ?_
    have := hv.1
    positivity
  have he := Approx.integral (f := fun k u => X G D t (a+u) k) zero_le_one
    (fun k => (X_cont G D t k).comp (continuous_const.add continuous_id')) hc
    (r.quadratic hD hr le_rfl (by norm_num)).summable.abs
    (fun k _ hv => r.X_bound D (ha.trans (le_add_of_nonneg_right hv.1)) k)
    (fun _ hv => r.X_sum hD hr (ha.trans (le_add_of_nonneg_right hv.1))
      (by linarith only [hu,hv.2]))
  rwa [scalar_xk ha,mul_one] at he

omit r in
theorem abs_one (hq : q ∈ Icc 0 1) : |q-1| ≤ 1 :=
  by rw [abs_le]; constructor <;> linarith only [hq.1,hq.2]

theorem log_dom (ha : 1 ≤ a) (hq : q ∈ Icc 0 1) (k : Grid 4)
    (s : ℝ) (hs : s ∈ Icc 0 (1/2)) :
    |(q-1)*X G G t (a+s*q) k| ≤ |insertion G G t 1 k| := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_one hq)).trans
    (r.X_bound G (ha.trans (le_add_of_nonneg_right (mul_nonneg hs.1 hq.1))) k)

theorem slice_bound (ha : 1 ≤ a) (hq : q ∈ Icc 0 1) (k : Grid 4) :
    |logSlice G t a k q| ≤ |insertion G G t 1 k| := by
  have he (s : ℝ) (hs : s ∈ uIoc (0:ℝ) (1/2)) :
      ‖(q-1)*X G G t (a+s*q) k‖ ≤ |insertion G G t 1 k| := by
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hs
    rw [Real.norm_eq_abs]
    exact r.log_dom ha hq k s ⟨hs.1.le,hs.2⟩
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [Real.norm_eq_abs, sub_zero,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hh
  exact hh.trans (mul_le_of_le_one_right (abs_nonneg _) (by norm_num))

theorem slice_sum (ha : 1 ≤ a) (hu : a ≤ 2) (hq : q ∈ Icc 0 1) :
    Approx (wt G t) (fun k => logSlice G t a k q) ((q-1)*κ/(a*(2*a+q))) (6500*d) := by
  have hp := zero_lt_one.trans_le ha
  have hn := hq.1
  have hc : ContinuousOn (fun s => (q-1)*(κ/(a+s*q)^2)) (Icc 0 (1/2)) := by
    refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun s hs => ?_)
    have := hs.1
    positivity
  have he : (G⁻¹*G).trace = 4 := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mp r.positive).ne')]
    simp
  have hf (s : ℝ) (hs : s ∈ Icc 0 (1/2)) :
      Approx (wt G t) (fun k => (q-1)*X G G t (a+s*q) k)
        ((q-1)*(κ/(a+s*q)^2)) (13000*d) := by
    have hh := r.X_sum r.entries r.symm
      (ha.trans (le_add_of_nonneg_right (mul_nonneg hs.1 hq.1)))
      (by linarith only [hu,mul_le_mul hs.2 hq.2 hq.1 (by norm_num : (0:ℝ) ≤ 1/2)])
    rw [he,div_self (by norm_num : (4:ℝ) ≠ 0),mul_one] at hh
    have := r.step
    exact (hh.scale (q-1)).mono (mul_le_of_le_one_left (by positivity) (abs_one hq))
  have hw := Approx.integral (f := fun k s => (q-1)*X G G t (a+s*q) k) (by norm_num)
    (fun k => continuous_const.mul ((X_cont G G t k).comp
      (by fun_prop : Continuous (fun s => a+s*q)))) hc
    (r.quadratic r.entries r.symm le_rfl (by norm_num)).summable.abs (r.log_dom ha hq) hf
  rwa [scalar_j_aux ha hq.1,show 13000*d*(1/2)=6500*d by ring] at hw

theorem J_sum (ha : 1 ≤ a) (hu : a ≤ 2) :
    Approx (wt G t) (J G t a) (κ*(1/a-(2+1/a)*Real.log (1+1/(2*a)))) (6500*d) := by
  have hp := zero_lt_one.trans_le ha
  have hc : ContinuousOn (fun q => (q-1)*κ/(a*(2*a+q))) (Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_
    have := hq.1
    positivity
  have he := Approx.integral zero_le_one (logSlice_cont G t a) hc
    (r.quadratic r.entries r.symm le_rfl (by norm_num)).summable.abs
    (fun k _ hq => r.slice_bound ha hq k) (fun _ hq => r.slice_sum ha hu hq)
  rwa [scalar_j ha,mul_one] at he

end Range
end Critical.TwoLoop.Quadrature

