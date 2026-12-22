import PaperAlignment.FiniteFourier

/-! Transforming the Gaussian damper by Fubini gives the return density.
The reciprocal time for this Fourier convention is 1/(4t). -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass
open scoped Topology
set_option maxHeartbeats 420000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) (p : X) {t : ℝ}

theorem spectral_integrable (ht : 0 < t) :
    Integrable (fun p : X => density m p * Real.exp (-t*squareSum p)) := by
  refine (gaussianProfile_integrable (n:=4) ht).mono' ?_ ?_
  · have := density_measurable m
    apply Measurable.aestronglyMeasurable
    unfold squareSum
    fun_prop
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_nonneg m p) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (density_le_one m p)

private theorem dual_heat (ht : 0 < t) (x : X) :
    (∫ p : X, (Real.exp (-t*squareSum p) : ℂ) * spatialCharacter p x) =
      ((Real.pi^2/t * (Real.exp (-squareSum x/(4*t))/t) : ℝ) : ℂ) := by
  let a := 1/(4*t)
  have ha : 0 < a := by unfold a; positivity
  have he (p : X) : (Real.exp (-t*squareSum p) : ℂ) * spatialCharacter p x =
      ((Real.pi^2/t^2:ℝ):ℂ) * ((euclideanHeat4 a p : ℂ) * spatialCharacter x p) := by
    have hc : spatialCharacter p x = spatialCharacter x p := by
      unfold spatialCharacter
      simp only [mul_comm (p _) (x _)]
    rw [hc,← mul_assoc,← Complex.ofReal_mul]
    congr 2
    unfold euclideanHeat4 a
    rw [show -squareSum p / (4*(1/(4*t))) = -t*squareSum p by field_simp; ring]
    have hπ := Real.pi_ne_zero
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul,euclideanHeat4_fourierMultiplier ha,← Complex.ofReal_neg,
    ← Complex.ofReal_exp,← Complex.ofReal_mul]
  congr 1
  unfold a
  rw [show -(1/(4*t)*squareSum x) = -squareSum x/(4*t) by ring]
  ring

private theorem spectral_joint (ht : 0 < t) :
    Integrable (Function.uncurry (fun p x : X =>
      (Real.exp (-t*squareSum p) : ℂ) * twisted m p x)) (volume.prod volume) := by
  refine ((gaussianProfile_integrable (n:=4) ht).mul_prod (density_int m)).mono' ?_ ?_
  · have hm := m.smooth.continuous.measurable
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry twisted spatialCharacter squareSum
    fun_prop
  filter_upwards with z
  simp only [Function.uncurry, norm_mul, norm_twisted, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, gaussianProfile,le_refl]

theorem spectral_heat (ht : 0 < t) :
    (∫ p : X, density m p * Real.exp (-t*squareSum p)) =
      Real.pi^2/t * weight (blend m) t := by
  apply Complex.ofReal_injective
  let F (p x : X) := (Real.exp (-t*squareSum p) : ℂ) * twisted (blend m) p x
  calc
    _ = ∫ p : X, ∫ x : X, F p x := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with p
      unfold F
      rw [integral_const_mul,Complex.ofReal_mul,mul_comm]
      exact congrArg (fun z : ℂ => _ * z) (density_formula m p).symm
    _ = ∫ x : X, ∫ p : X, F p x := integral_integral_swap (spectral_joint (blend m) ht)
    _ = _ := by
      rw [weight,← integral_const_mul,← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with x
      have hF (p : X) : F p x = ((blend m).φ x : ℂ) *
          ((Real.exp (-t*squareSum p) : ℂ) * spatialCharacter p x) := by
        unfold F twisted
        ring
      simp_rw [hF]
      rw [integral_const_mul,dual_heat ht,← Complex.ofReal_mul]
      congr 1
      ring

end Critical.TwoLoop.Return.FinitePart
end

