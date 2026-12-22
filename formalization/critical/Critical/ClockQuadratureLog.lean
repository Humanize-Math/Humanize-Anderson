import Critical.ClockQuadratureRule

/-! A nonsingular integral for the J(x/2) contraction and its uniform heat average. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set

variable {G : KineticMatrix} {t d s : ℝ}

def damp (G : KineticMatrix) (t : ℝ) (k : Grid 4) (s : ℝ) :=
  ∫ q in (0:ℝ)..1, (1-q)*insertion G G t (1+q*s) k

def logarithmic (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  ∫ s in (0:ℝ)..(1/2), damp G t k s

theorem damp_continuous (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    Continuous (damp G t k) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s q => (1-q)*insertion G G t (1+q*s) k)
  unfold Function.uncurry insertion gauss
  fun_prop

namespace Rule

variable (r : Rule G t d)
include r

theorem damp_bound (k : Grid 4) (hs : 0 ≤ s) (q : ℝ) (hq : q ∈ Icc 0 1) :
    |(1-q)*insertion G G t (1+q*s) k| ≤ |insertion G G t 1 k| := by
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hq.2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hq.1)).trans ?_
  simp only [insertion,abs_mul,gauss,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (r.mono (le_add_of_nonneg_right
    (mul_nonneg hq.1 hs)) k) (abs_nonneg _)

theorem damp_integrated (hs : s ∈ Icc 0 (1/2)) :
    Approx (wt G t) (fun k => damp G t k s) (κ/(1+s)) (13000*d) := by
  have he : (G⁻¹*G).trace = 4 := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mp r.positive).ne')]
    simp
  have hf (q : ℝ) (hq : q ∈ Icc 0 1) :
      Approx (wt G t) (fun k => (1-q)*insertion G G t (1+q*s) k)
        ((1-q)*(κ*4/(2*(1+q*s)^3))) (13000*d) := by
    have hu := r.quadratic r.entries r.symm (le_add_of_nonneg_right (mul_nonneg hq.1 hs.1))
      (by linarith only [mul_le_mul hq.2 hs.2 hs.1 zero_le_one])
    rw [he] at hu
    refine (hu.scale (1-q)).mono ?_
    have hp := r.step
    exact mul_le_of_le_one_left (by positivity)
      (by rw [abs_of_nonneg (sub_nonneg.mpr hq.2)]; exact sub_le_self _ hq.1)
  have hc := Approx.integral
    (f := fun k q => (1-q)*insertion G G t (1+q*s) k)
    zero_le_one (fun _ => by unfold insertion gauss; fun_prop) (damp_cont hs.1)
    (r.quadratic r.entries r.symm le_rfl (by norm_num)).summable.abs
    (fun k => r.damp_bound k hs.1) hf
  rwa [damp_integral hs.1,mul_one] at hc

theorem log_term :
    Approx (wt G t) (logarithmic G t) (κ*Real.log (3/2)) (6500*d) := by
  have hb (k : Grid 4) (s : ℝ) (hs : s ∈ Icc 0 (1/2)) :
      |damp G t k s| ≤ |insertion G G t 1 k| := by
    have h₀ (q : ℝ) (hq : q ∈ Set.uIoc (0:ℝ) 1) :
        ‖(1-q)*insertion G G t (1+q*s) k‖ ≤ |insertion G G t 1 k| := by
      rw [Set.uIoc_of_le zero_le_one] at hq
      rw [Real.norm_eq_abs]
      exact r.damp_bound k hs.1 q ⟨hq.1.le,hq.2⟩
    simpa only [Real.norm_eq_abs, sub_zero,abs_one,mul_one,damp] using
      intervalIntegral.norm_integral_le_of_norm_le_const h₀
  have ha := Approx.integral (f := damp G t) (by norm_num) (damp_continuous G t)
    log_cont (r.quadratic r.entries r.symm le_rfl (by norm_num)).summable.abs
    hb (fun _ hs => r.damp_integrated hs)
  rwa [log_integral,show 13000*d*(1/2)=6500*d by ring] at ha

end Rule

end Critical.TwoLoop.Quadrature

