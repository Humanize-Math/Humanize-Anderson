import Critical.PoissonCircle

/-! The inverse Cayley transform on the disk and on the arc
parametrized by the finite part of the real boundary. -/
noncomputable section
namespace Critical.Poisson
open Complex MeasureTheory Set
open scoped Real
set_option maxHeartbeats 480000

def cayley (z : ℂ) : ℂ := I*(1+z)/(1-z)

theorem cayley_zero : cayley 0 = I := by simp [cayley]

theorem denom {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he,norm_one] at hz
  exact lt_irrefl _ hz

theorem cayley_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (cayley z).im := by
  have he : (cayley z).im = (1-‖z‖^2)/normSq (1-z) := by
    rw [cayley,Complex.div_im,Complex.sq_norm]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      Complex.normSq_apply]
    ring
  rw [he]
  exact div_pos (sub_pos.mpr (by nlinarith only [hz,norm_nonneg z]))
    (Complex.normSq_pos.mpr (denom hz))

theorem cayley_diff {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ cayley z :=
  ((differentiableAt_const I).mul ((differentiableAt_const 1).add differentiableAt_id)).div
    ((differentiableAt_const 1).sub differentiableAt_id) (denom hz)

private theorem exp_angle (x : ℝ) :
    circleMap 0 1 (angle x) = -((1+(x:ℂ)*I)/(1-(x:ℂ)*I)) := by
  let a := Real.arctan x
  have hs : Real.sin a = x*Real.cos a := by
    unfold a
    rw [Real.sin_arctan,Real.cos_arctan]
    ring
  have hn : (Real.cos a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cos_arctan_pos x).ne'
  have he : Complex.exp (a*I) = ↑(Real.cos a)*(1+(x:ℂ)*I) := by
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,hs,Complex.ofReal_mul]
    ring
  have hf : Complex.exp (-(a*I)) = ↑(Real.cos a)*(1-(x:ℂ)*I) := by
    rw [← neg_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      ← Complex.ofReal_cos,← Complex.ofReal_sin,hs,Complex.ofReal_mul]
    ring
  rw [circleMap_zero,Complex.ofReal_one,one_mul,angle,Complex.ofReal_add,add_mul,
    Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul,
    show (↑(2*Real.arctan x):ℂ)*I = (↑a:ℂ)*I - -(↑a*I) by
      unfold a; push_cast; ring,
    Complex.exp_sub,he,hf,mul_div_mul_left _ _ hn]

private theorem boundary (x : ℝ) :
    1-circleMap 0 1 (angle x) ≠ 0 ∧ cayley (circleMap 0 1 (angle x)) = x := by
  have hn : 1-(x:ℂ)*I ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
  have hp : 1+circleMap 0 1 (angle x) = (-2*(x:ℂ)*I)/(1-(x:ℂ)*I) := by
    rw [exp_angle]; field_simp; ring
  have hm : 1-circleMap 0 1 (angle x) = 2/(1-(x:ℂ)*I) := by
    rw [exp_angle]; field_simp; ring
  have hh : 1-circleMap 0 1 (angle x) ≠ 0 := hm.symm ▸ div_ne_zero (by norm_num) hn
  refine ⟨hh,?_⟩
  rw [cayley,div_eq_iff hh,hp,hm,← mul_div_assoc,← mul_div_assoc]
  congr 1
  rw [show I * (-2*(x:ℂ)*I) = -2*x*(I*I) by ring,I_mul_I]
  ring

theorem cayley_angle (x : ℝ) : cayley (circleMap 0 1 (angle x)) = x := (boundary x).2

def radius (s : ℝ) := 1/(1+s^2)

theorem radius_pos (s : ℝ) : 0 < radius s := by unfold radius; positivity

theorem radius_lt {s : ℝ} (hs : s ≠ 0) : radius s < 1 :=
  (div_lt_one (by positivity : 0 < 1+s^2)).mpr (lt_add_of_pos_right _ (sq_pos_of_ne_zero hs))

theorem radius_zero : radius 0 = 1 := by simp [radius]

def image (z : ℝ × ℝ) := circleMap 0 (radius z.1) (angle z.2)

theorem image_lt (z : ℝ × ℝ) (hz : z.1 ≠ 0) : ‖image z‖ < 1 := by
  rw [image,norm_circleMap_zero,abs_of_pos (radius_pos _)]
  exact radius_lt hz

theorem image_nonneg (z : ℝ × ℝ) : 0 ≤ (cayley (image z)).im := by
  by_cases hz : z.1 = 0
  · rw [image,hz,radius_zero,cayley_angle,Complex.ofReal_im]
  · exact (cayley_pos (image_lt z hz)).le

theorem image_continuous : Continuous (fun z => cayley (image z)) := by
  have hr : Continuous radius := continuous_const.div (continuous_const.add
    (continuous_id.pow 2)) (fun s => by positivity)
  have he : Continuous image := by
    unfold image
    simp only [circleMap_zero]
    exact (Complex.continuous_ofReal.comp (hr.comp continuous_fst)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (angle_continuous.comp continuous_snd)).mul continuous_const))
  refine (continuous_const.mul (continuous_const.add he)).div
    (continuous_const.sub he) (fun z => ?_)
  by_cases hz : z.1 = 0
  · rw [image,hz,radius_zero]
    exact (boundary _).1
  · exact denom (image_lt z hz)

end Critical.Poisson

