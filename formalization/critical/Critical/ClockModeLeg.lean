import Critical.ClockModeRates

/-! Exact log-time differentiation of the cutoff legs of Wdirect. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes Physical MeasureTheory Set Shield.Alarm.Mass
set_option maxHeartbeats 450000

def scaled (f : ℝ → ℝ) (u : ℝ) := ∫ s in (0:ℝ)..1, f (s*u)

theorem scaled_eq (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    scaled f u = u⁻¹ * (∫ y in (0:ℝ)..u, f y) := by
  rw [scaled,intervalIntegral.integral_comp_mul_right f hu.ne',zero_mul,one_mul,smul_eq_mul]

theorem scaled_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x => scaled f (radiusTime x))
      (2*f (radiusTime t)-2*scaled f (radiusTime t)) t := by
  have hh := (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := radiusTime t)
    (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).comp t (radius_deriv t)
  have he : (fun x => scaled f (radiusTime x)) =
      fun x => (radiusTime x)⁻¹ * (∫ y in (0:ℝ)..radiusTime x, f y) :=
    funext fun _ => scaled_eq f (pos _)
  have hp := pos t
  rw [he,scaled_eq f hp]
  convert ((radius_deriv t).inv hp.ne').mul hh using 1
  dsimp only [Function.comp_apply]
  field_simp
  ring

theorem cutoff_deriv (c t : ℝ) :
    HasDerivAt (fun u => cutoff (radiusTime u*c))
      (2*Real.exp (-(radiusTime t*c))-2*cutoff (radiusTime t*c)) t := by
  have he (u : ℝ) : cutoff (radiusTime u*c) =
      scaled (fun z => Real.exp (-(z*c))) (radiusTime u) := by
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only
    congr 1
    ring
  simp_rw [he]
  exact scaled_deriv (by fun_prop) t

def kernelSlope (c s : ℝ) :=
  ∫ q in (0:ℝ)..1, (q-1)*c*Real.exp (-(q*s)*c)

theorem kernelSlope_cont (c : ℝ) : Continuous (kernelSlope c) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s q => (q-1)*c*Real.exp (-(q*s)*c))
  unfold Function.uncurry
  fun_prop

theorem kernelSlope_eq (c : ℝ) {s : ℝ} (hs : 0 < s) :
    kernelSlope c s = (cutoff (s*c)-1)/s := by
  rw [show (cutoff (s*c)-1)/s = -((1-cutoff (s*c))/s) by ring,kernel_difference _ s hs,
    ← intervalIntegral.integral_neg,kernelSlope]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  ring

theorem halfJ_scaled (c : ℝ) {u : ℝ} (hu : 0 < u) :
    halfJ (u*c) = ∫ s in (0:ℝ)..(1/2)*u, kernelSlope c s := by
  have he := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1/2) (kernelSlope c) hu.ne'
  rw [zero_mul,smul_eq_mul] at he
  rw [← mul_inv_cancel_left₀ hu.ne' (∫ s in (0:ℝ)..(1/2)*u, kernelSlope c s),← he,
    ← intervalIntegral.integral_const_mul,halfJ]
  apply intervalIntegral.integral_congr_ae
  refine .of_forall fun s hs => ?_
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hs
  have hp := hs.1
  rw [kernelSlope_eq c (mul_pos hp hu),mul_assoc]
  field_simp
  ring

theorem halfJ_deriv (c t : ℝ) :
    HasDerivAt (fun u => halfJ (radiusTime u*c))
      (2*(cutoff (radiusTime t*c/2)-1)) t := by
  have hf := kernelSlope_cont c
  have he : (fun u => halfJ (radiusTime u*c)) =
      fun u => ∫ s in (0:ℝ)..(1/2)*radiusTime u, kernelSlope c s :=
    funext fun _ => halfJ_scaled c (pos _)
  have hh := (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := (1/2)*radiusTime t)
    (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).comp t
      ((radius_deriv t).const_mul (1/2))
  rw [he]
  convert hh using 1
  have hp := pos t
  rw [kernelSlope_eq _ (by positivity),show (1/2)*radiusTime t*c = radiusTime t*c/2 by ring]
  field_simp
  ring

end Critical.TwoLoop.Quadrature

