import PAM4D.PeriodLiftFourierIdentity

/-! Literal Euclidean localization tested on a fundamental cell. -/

open Function MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

theorem periodLiftCharacter_add_grid {n : ℕ} {L : ℝ} (hL : 0 < L)
    (k m : Grid n) (x : Coordinates n) :
    periodLiftCharacter (gridPoint (2*Real.pi/L) k) (x + gridPoint L m) =
      periodLiftCharacter (gridPoint (2*Real.pi/L) k) x := by
  have hp (j : Fin n) : gridPoint (2 * Real.pi / L) k j * gridPoint L m j =
      2 * Real.pi * ((k j * m j : ℤ) : ℝ) := by
    simp only [gridPoint, Int.cast_mul]
    field_simp [hL.ne']
    ring
  have hphase : (∑ j, gridPoint (2 * Real.pi / L) k j * (x + gridPoint L m) j) =
      (∑ j, gridPoint (2 * Real.pi / L) k j * x j) +
        2*Real.pi * ((∑ j, k j * m j : ℤ) : ℝ) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hp, Int.cast_sum, ← Finset.mul_sum]
  unfold periodLiftCharacter
  rw [hphase, Complex.ofReal_add, add_mul, Complex.exp_add]
  suffices Complex.exp ((↑(2 * Real.pi * (↑(∑ j, k j * m j : ℤ) : ℝ)) : ℂ) * Complex.I) = 1 by
    rw [this, mul_one]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  rw [show (2 : ℂ) * (Real.pi : ℂ) * (↑(∑ j, k j*m j : ℤ) : ℂ) * Complex.I =
    (↑(∑ j, k j*m j : ℤ) : ℂ) * (2*(Real.pi : ℂ)*Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

def periodLiftUnfoldedTest {n : ℕ} (L : ℝ) (η : Coordinates n → ℂ)
    (u x : Coordinates n) : ℂ :=
  ∑' m : Grid n, periodLiftCharacter (-u) (x + gridPoint L m) * η (x + gridPoint L m)

/-- Euclidean pairing with a localized periodic function equals the
fundamental-cell pairing with the periodized oscillatory test. -/
theorem periodLift_pairing_eq_cell {n : ℕ} {L : ℝ} (hL : 0 < L)
    {F η : Coordinates n → ℂ} (hF : Measurable F) (hη : Measurable η)
    (hp : ∀ x (m : Grid n), F (x + gridPoint L m) = F x)
    {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (hI : Integrable η) (u : Coordinates n) :
    (∫ x, periodLiftCharacter (-u) x * η x * F x) =
      ∫ x in periodCell L, periodLiftUnfoldedTest L η u x * F x := by
  let g (x : Coordinates n) := periodLiftCharacter (-u) x * η x * F x
  have hc : Continuous (periodLiftCharacter (-u)) := by
    unfold periodLiftCharacter
    fun_prop
  have hg : Measurable g := (hc.measurable.mul hη).mul hF
  have hgi : Integrable g := by
    refine (hI.norm.mul_const M).mono' hg.aestronglyMeasurable (.of_forall fun x => ?_)
    have hn : ‖periodLiftCharacter (-u) x‖ = 1 := by
      unfold periodLiftCharacter
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [g, norm_mul, hn, one_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
  change (∫ x, g x) = _
  rw [← integral_complex_periodize hL hg hgi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [g, hp, periodLiftUnfoldedTest, tsum_mul_right]

/-- The tested physical unfolding gives exactly the translated
angular Fourier multiplier on every torus character. -/
theorem periodLift_unfoldedTest_character_coeff {n : ℕ} {L : ℝ} (hL : 0 < L)
    {η : Coordinates n → ℂ} (hη : Measurable η) (hI : Integrable η)
    (u : Coordinates n) (k : Grid n) :
    (∫ x in periodCell L, periodLiftUnfoldedTest L η u x *
      periodLiftCharacter (gridPoint (2*Real.pi/L) k) x) =
      periodLiftSpatialFourier η (gridPoint (2*Real.pi/L) k - u) := by
  have hc : Continuous (periodLiftCharacter (gridPoint (2*Real.pi/L) k)) := by
    unfold periodLiftCharacter
    fun_prop
  rw [← periodLift_pairing_eq_cell hL hc.measurable hη
    (fun x m => periodLiftCharacter_add_grid hL k m x) (M := 1) (fun x => by
      unfold periodLiftCharacter
      exact (Complex.norm_exp_ofReal_mul_I _).le) hI u]
  apply integral_congr_ae
  filter_upwards with x
  have hh : periodLiftCharacter (-u) x *
      periodLiftCharacter (gridPoint (2*Real.pi/L) k) x =
      periodLiftCharacter (gridPoint (2*Real.pi/L) k - u) x := by
    unfold periodLiftCharacter
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
    congr 4
    funext j
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring
  rw [mul_right_comm, hh]

end PAM4D
