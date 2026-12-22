import Critical.LoopDirection

/-! The cutoff derivative of the covariance is the Fourier
transform of a signed smooth density. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

def phase (d : I) (x : X) := ∑ i, periodicFrequency 1 d i * x i

theorem phase_cont (d : I) : Continuous (phase d) := by
  unfold phase
  fun_prop

theorem phase_smul (d : I) (x : X) (r : ℝ) : phase d (r • x) = r*phase d x := by
  simp only [phase,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm r]

theorem phase_sum (k d : I) (x : X) : phase (k+d) x = phase k x + phase d x := by
  simp [phase,periodicFrequency,gridPoint,mul_add,add_mul,Finset.sum_add_distrib]

theorem phase_sub (k d : I) (x : X) : phase (k-d) x = phase k x - phase d x := by
  simp [phase,periodicFrequency,gridPoint,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem phase_sq (hd : Short d) (x : X) : phase d x ^2 ≤ 1024*squareSum x :=
  (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (periodicFrequency 1 d) x).trans
    (mul_le_mul_of_nonneg_right hd (squareSum_nonneg x))

def tone (L : ℝ) (d : I) (x : X) := Real.cos (L⁻¹*phase d x)

theorem tone_cont (L : ℝ) (d : I) : Continuous (tone L d) :=
  Real.continuous_cos.comp (continuous_const.mul (phase_cont d))

theorem tone_eq (L : ℝ) (d : I) (x : X) :
    (spatialCharacter (periodicFrequency L d) x).re = tone L d x := by
  have hh : ∑ i, periodicFrequency L d i*x i = L⁻¹*phase d x := by
    rw [rescale]
    simp only [phase,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [spatialCharacter,← Complex.ofReal_sum,hh,Complex.exp_re]
  simp [tone,Complex.mul_re,Complex.mul_im]

theorem tone_add (L : ℝ) (k d : I) (x : X) :
    2*tone L k x - tone L (k+d) x - tone L (k-d) x =
    (2-2*tone L d x)*tone L k x := by
  unfold tone
  rw [phase_sum,phase_sub,mul_add,mul_sub,Real.cos_add,Real.cos_sub]
  ring

theorem tone_heat (hL : 0 < L) (ht : 0 < t) (x : X) :
    HasSum (fun k : I => multiplier L t k * tone L k x) (periodHeat4Real L t x) := by
  have hh := (heat_series hL ht x).mapL Complex.reCLM
  simpa only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,tone_eq] using hh

variable (m : UnitTorusMollifier)
theorem change_integral (L : ℝ) (k : I) :
    change m L⁻¹ k = ∫ x, velocity (pair m) x * tone L k x := by
  let ξ := periodicFrequency L k
  have hp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (transform_derivative (pair m) ξ)
  simp only [Function.comp_def,Complex.reCLM_apply,pair_spectrum,Complex.ofReal_re] at hp
  have hh := (spectrum_derivative m ξ).unique hp
  rw [change,← rescale,hh,transformChange]
  have hi : Integrable (fun x => velocity (pair m) x • spatialCharacter ξ x) :=
    ((velocity_smooth _).continuous.smul (by unfold spatialCharacter;fun_prop)).integrable_of_hasCompactSupport
      (velocity_compact _).smul_right
  have hj : (∫ x, (velocity (pair m) x • spatialCharacter ξ x).re) =
      (∫ x, velocity (pair m) x • spatialCharacter ξ x).re := integral_re hi
  rw [← hj]
  simp only [ξ,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,tone_eq]

def increment (L : ℝ) (d : I) (x : X) := velocity (pair m) x * (2-2*tone L d x)

theorem increment_cont (L : ℝ) (d : I) : Continuous (increment m L d) :=
  (velocity_smooth _).continuous.mul (continuous_const.sub (continuous_const.mul (tone_cont _ _)))

theorem increment_int (L : ℝ) (d : I) : Integrable (increment m L d) :=
  (increment_cont m L d).integrable_of_hasCompactSupport (velocity_compact _).mul_right

theorem increment_mode (L : ℝ) (d k : I) :
    (∫ x, increment m L d x * tone L k x) =
    2*change m L⁻¹ k - change m L⁻¹ (k+d) - change m L⁻¹ (k-d) := by
  have hi (j : I) : Integrable (fun x => velocity (pair m) x * tone L j x) :=
    ((velocity_smooth _).continuous.mul (tone_cont _ _)).integrable_of_hasCompactSupport
      (velocity_compact _).mul_right
  have hi' : Integrable (fun x => 2 * (velocity (pair m) x * tone L k x) - velocity (pair m) x * tone L (k+d) x) :=
    ((hi k).const_mul 2).sub (hi (k+d))
  simp_rw [change_integral]
  rw [← integral_const_mul,← integral_sub ((hi k).const_mul _) (hi (k+d)),
    ← integral_sub hi' (hi (k-d))]
  apply integral_congr_ae
  filter_upwards with x
  rw [increment,mul_assoc,← tone_add]
  ring

end Critical.TwoLoop.Return.Difference
