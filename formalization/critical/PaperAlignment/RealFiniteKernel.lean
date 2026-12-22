import PaperAlignment.RealFiniteGram

/-! Fourier inversion after a Gram change of variables. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

theorem euclidean_character (ht : 0 < t) (x : X) :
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


theorem elliptic_character (hQ : Q ∈ interior) (ht : 0 < t) (x : X) :
    (∫ p : X, (Real.exp (-t*matrixForm (Matrix.of Q) p) : ℂ) * spatialCharacter p x) =
      ((lead Q /t^2 * Real.exp (-(dualRadius Q x)^2/(4*t)) : ℝ) : ℂ) := by
  obtain ⟨B,hB,hd,hu⟩ := dual_factor hQ
  let y := (B⁻¹).transpose *ᵥ x
  let f := fun p : X => (Real.exp (-t*squareSum p) : ℂ) * spatialCharacter p y
  have hc : Measurable f := by unfold f spatialCharacter squareSum; fun_prop
  have he (p : X) : (Real.exp (-t*matrixForm (Matrix.of Q) p) : ℂ) * spatialCharacter p x =
      f (B.toLin' p) := by
    change _ = (Real.exp (-t*squareSum (B *ᵥ p)) : ℂ) *
      spatialCharacter (B *ᵥ p) ((B⁻¹).transpose *ᵥ x)
    rw [dual_character hu,← tensor_form,hB,Quadrature.gram_form]
  have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi (isUnit_iff_ne_zero.mp hu)
  have hl : Measurable B.toLin' := B.toLin'.continuous_of_finiteDimensional.measurable
  simp_rw [he]
  rw [← integral_map hl.aemeasurable hc.aestronglyMeasurable,hm,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_inv,Complex.real_smul]
  rw [show (∫ p, f p) = _ from euclidean_character ht y,← Complex.ofReal_mul,
    dual_radius_square hB,lead,hd]
  congr 1
  unfold y
  ring

theorem elliptic_joint (hQ : Q ∈ interior) (ht : 0 < t) :
    Integrable (Function.uncurry (fun p x : X =>
      (Real.exp (-t*matrixForm (Matrix.of Q) p) : ℂ) * twisted m p x)) (volume.prod volume) := by
  refine ((gaussian hQ ht).1.mul_prod (density_int m)).mono' ?_ ?_
  · have hm := m.smooth.continuous.measurable
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry twisted spatialCharacter matrixForm
    fun_prop
  filter_upwards with z
  simp only [Function.uncurry, norm_mul, norm_twisted, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,le_refl]

end Critical.TwoLoop.Return.FinitePart
end
