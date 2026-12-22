import Critical.ClockQuadratureScalar

/-! Integrated heat and quadratic insertions at frequencies on the unit torus. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set

structure Rule (G : KineticMatrix) (t d : ℝ) : Prop where
  positive : 0 < Real.sqrt G.det
  cube : matrixCube G (1/32)
  symm : ∀ i j, G i j = G j i
  time : 0 < t
  step : 0 < d
  small : d ≤ 1/128
  window : t*2 ≤ d^4

variable {G D : KineticMatrix} {t v d : ℝ}

def leg (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  ∫ q in (0:ℝ)..1, gauss G t (1+q) k

def tilted (G D : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  ∫ q in (0:ℝ)..1, insertion G D t (1+q) k

namespace Rule

variable (r : Rule G t d)
include r

theorem wide : matrixCube G (1/8) := fun i j => (r.cube i j).trans (by norm_num)

theorem entries (i j) : |G i j| ≤ 2 := by
  have he := r.cube i j
  rw [Matrix.one_apply] at he
  split_ifs at he <;> rw [abs_le] <;> constructor <;> linarith only [abs_le.mp he]

theorem mono (hv : 1 ≤ v) (k : Grid 4) : gauss G t v k ≤ gauss G t 1 k :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv)
    (arg_nonneg r.wide r.time k))

theorem main (hv : 1 ≤ v) (hu : v ≤ 2) :
    Approx (wt G t) (gauss G t v) (κ/v^2) (2000*d) := by
  have h := r.step
  have h' := r.small
  have hp := zero_lt_one.trans_le hv
  have hx := (pow_le_pow_left₀ h.le h' 2).trans (by norm_num : (1/128:ℝ)^2 ≤ 1/4096)
  have he := calibration r.positive r.wide r.symm r.time hp (sq_pos_of_pos h) hx
    (by rw [← pow_mul]; exact (mul_le_mul_of_nonneg_left hu r.time.le).trans r.window)
  have hk : κ/v^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact κ_le.trans (one_le_pow₀ hv)
  exact ⟨gaussian_sum r.positive r.wide r.symm r.time hp,he.trans
    ((mul_le_of_le_one_right (by positivity) hk).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [h,h',mul_le_mul_of_nonneg_right h' h.le])
        (by norm_num)))⟩

theorem quadratic (hD : ∀ i j, |D i j| ≤ 2) (hr : ∀ i j, D i j = D j i)
    (hv : 1 ≤ v) (hu : v ≤ 2) :
    Approx (wt G t) (insertion G D t v) (κ*(G⁻¹*D).trace/(2*v^3)) (13000*d) := by
  have h := r.step
  have hp := zero_lt_one.trans_le hv
  obtain ⟨hs,he⟩ := inserted r.positive r.cube r.symm hD hr h r.small r.time hp
    ((mul_le_mul_of_nonneg_left hu r.time.le).trans r.window)
  refine ⟨hs,he.trans (mul_le_of_le_one_right (by positivity) ?_)⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact κ_le.trans (one_le_pow₀ hv)

theorem ordinary :
    Approx (wt G t) (gauss G t 1) κ (2000*d) := by
  simpa only [one_pow,div_one] using r.main le_rfl (by norm_num)

theorem integrated :
    Approx (wt G t) (leg G t) (κ/2) (2000*d) := by
  have hc := Approx.integral (f := fun k q => gauss G t (1+q) k) zero_le_one
    (fun k => by unfold gauss; fun_prop) plain_cont r.ordinary.summable
    (fun k q hq => by
      simp only [gauss,abs_of_pos (Real.exp_pos _)]
      exact r.mono (le_add_of_nonneg_right hq.1) k)
    (fun q hq => r.main (le_add_of_nonneg_right hq.1) (by linarith only [hq.2]))
  rwa [plain_integral,mul_one] at hc

theorem tilted_integral (hD : ∀ i j, |D i j| ≤ 2) (hr : ∀ i j, D i j = D j i) :
    Approx (wt G t) (tilted G D t) (3*κ*(G⁻¹*D).trace/16) (13000*d) := by
  have h₀ := (r.quadratic hD hr le_rfl (by norm_num)).summable.abs
  have hc := Approx.integral (f := fun k q => insertion G D t (1+q) k) zero_le_one
    (fun k => by unfold insertion gauss; fun_prop) (inserted_cont (G⁻¹*D).trace) h₀
    (fun k q hq => by
      change |arg D t k * gauss G t (1+q) k| ≤ |arg D t k * gauss G t 1 k|
      simp only [abs_mul,gauss,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (r.mono (le_add_of_nonneg_right hq.1) k)
        (abs_nonneg _))
    (fun q hq => r.quadratic hD hr (le_add_of_nonneg_right hq.1)
      (by linarith only [hq.2]))
  rwa [inserted_integral,mul_one] at hc

end Rule

end Critical.TwoLoop.Quadrature

