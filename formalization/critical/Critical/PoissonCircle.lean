import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Circle means and the parameter change for the arc lying above
the real segment [-1,1] under the inverse Cayley map. -/
noncomputable section
namespace Critical.Poisson
open Complex MeasureTheory Set
open scoped Real
set_option maxHeartbeats 420000

theorem circle_mean {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 r)) :
    (∫ θ in (0:ℝ)..(2*π), (f (circleMap 0 r θ)).re) = 2*π*(f 0).re := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hd.continuousOn.comp_continuous (continuous_circleMap _ _)
      (fun θ => circleMap_mem_closedBall _ hr.le θ)
  have he : (∫ θ in (0:ℝ)..(2*π), f (circleMap 0 r θ)) = (2*π:ℂ)*f 0 := by
    have hh := hd.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
    rw [circleIntegral,smul_eq_mul] at hh
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [← intervalIntegral.integral_const_mul,
      show I * (2*(π:ℂ)*f 0) = 2*(π:ℂ)*I*f 0 by ring,← hh]
    apply intervalIntegral.integral_congr
    intro θ _
    have hz := circleMap_ne_mem_ball (c := (0:ℂ)) (Metric.mem_ball_self hr) θ
    simp only [deriv_circleMap,smul_eq_mul,sub_zero]
    field_simp
    ring
  have hn : (0:ℝ) ≤ 2*π := by positivity
  rw [intervalIntegral.integral_of_le hn] at he ⊢
  exact (integral_re (hc.intervalIntegrable _ _).1).trans
    (by rw [he]; simp [Complex.mul_re])

def angle (x : ℝ) := π+2*Real.arctan x

theorem angle_continuous : Continuous angle :=
  continuous_const.add (continuous_const.mul Real.continuous_arctan)

theorem arc_bound (g : ℝ → ℝ) (hg : Continuous g) (hp : ∀ θ, 0 ≤ g θ) :
    (∫ x in (-1)..1, g (angle x)) ≤ ∫ θ in (0:ℝ)..(2*π), g θ := by
  let d (x : ℝ) := 2*(1/(1+x^2))
  have hd : Continuous d := continuous_const.mul (continuous_const.div
    (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity))
  have hθ (x : ℝ) : HasDerivAt angle (d x) x :=
    ((Real.hasDerivAt_arctan x).const_mul 2).const_add π
  have hle (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : 1 ≤ d x := by
    have hx' := sq_le_sq.mpr (by simpa using abs_le.mpr hx : |x| ≤ |(1:ℝ)|)
    unfold d
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hx']
  have hc := hg.comp angle_continuous
  refine (intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (hc.intervalIntegrable _ _) ((hc.mul hd).intervalIntegrable _ _)
    (fun x hx => le_mul_of_one_le_right (hp _) (hle x hx))).trans ?_
  rw [intervalIntegral.integral_comp_mul_deriv (fun x _ => hθ x) hd.continuousOn hg]
  have h₀ : angle (-1) = π/2 := by rw [angle,Real.arctan_neg,Real.arctan_one]; ring
  have h₁ : angle 1 = 3*π/2 := by rw [angle,Real.arctan_one]; ring
  rw [h₀,h₁]
  exact intervalIntegral.integral_mono_interval (by positivity)
    (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
    (.of_forall hp) (hg.intervalIntegrable _ _)

end Critical.Poisson

