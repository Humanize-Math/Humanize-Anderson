import PAM4D.PeriodLiftH7
import PAM4D.LaplaceInversion
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact angular Fourier identity for spatially weighted periodic
trigonometric polynomials, with time kept as the nonperiodic variable. -/

open Filter Function MeasureTheory VectorFourier
open scoped BigOperators ENNReal FourierTransform

noncomputable section

namespace PAM4D

def periodLiftCharacter {n : ℕ} (p x : Coordinates n) : ℂ :=
  Complex.exp ((↑(∑ j, p j * x j) : ℂ) * Complex.I)

private theorem periodLiftCharacter_continuous {n : ℕ} (p : Coordinates n) :
    Continuous (periodLiftCharacter p) := by
  unfold periodLiftCharacter
  fun_prop

private theorem periodLiftCharacter_norm {n : ℕ} (p x : Coordinates n) :
    ‖periodLiftCharacter p x‖ = 1 := by
  unfold periodLiftCharacter
  exact Complex.norm_exp_ofReal_mul_I _

private theorem periodLiftCharacter_mul {n : ℕ} (p q x : Coordinates n) :
    periodLiftCharacter p x * periodLiftCharacter q x = periodLiftCharacter (p+q) x := by
  unfold periodLiftCharacter
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 3
  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]

def periodLiftSpatialFourier {n : ℕ} (η : Coordinates n → ℂ) (p : Coordinates n) : ℂ :=
  ∫ x, periodLiftCharacter p x * η x

def periodLiftH7Damp {n : ℕ} (σ : ℝ) (u : Coordinates n) : ℂ :=
  (((Real.sqrt (periodLiftSpaceTimeBase σ u))⁻¹ ^ 7 : ℝ) : ℂ)

theorem periodLiftH7Kernel_mul_damp {n : ℕ} (G : Coordinates n → ℂ)
    (σ : ℝ) (u p : Coordinates n) :
    periodLiftH7Kernel G σ u p * periodLiftH7Damp σ p =
      periodLiftH7Damp σ u * G (p-u) := by
  have hb : 0 < periodLiftSpaceTimeBase σ p := by
    unfold periodLiftSpaceTimeBase bracketSq
    positivity
  have h : ((Real.sqrt (periodLiftSpaceTimeBase σ p) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne'
  have hu : ((Real.sqrt (periodLiftSpaceTimeBase σ u) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply (Real.sqrt_pos.mpr _).ne'
    unfold periodLiftSpaceTimeBase bracketSq
    positivity
  unfold periodLiftH7Kernel periodLiftH7Damp
  push_cast
  field_simp [h, hu]
  ring

def periodLiftTimePolynomial {n : ℕ} (L : ℝ) (s : Finset (Grid n))
    (v : Grid n → ℝ → ℂ) (z : ℝ × Coordinates n) : ℂ :=
  (Real.sqrt (L⁻¹ ^ n) : ℂ) *
    ∑ k ∈ s, v k z.1 * periodLiftCharacter (gridPoint (2 * Real.pi / L) k) z.2

def periodLiftAngularSpaceTimeFourier {n : ℕ} (f : ℝ × Coordinates n → ℂ)
    (σ : ℝ) (u : Coordinates n) : ℂ :=
  ∫ z : ℝ × Coordinates n, Complex.exp (↑(-(σ*z.1)) * Complex.I) *
    (periodLiftCharacter (-u) z.2 * f z) ∂((volume : Measure ℝ).prod volume)

/-- In physical coordinates the weighted transform of a periodic
trigonometric polynomial is exactly the finite lift formula. The spatial
transform in the multiplier is at p−u and the time transform is the
same angular transform as on the torus. -/
theorem periodLiftAngularSpaceTimeFourier_polynomial {n : ℕ} (L : ℝ) (s : Finset (Grid n))
    {v : Grid n → ℝ → ℂ} (hv : ∀ k ∈ s, Integrable (v k))
    {η : Coordinates n → ℂ} (hη : Integrable η) (σ : ℝ) (u : Coordinates n) :
    periodLiftH7Damp σ u *
        periodLiftAngularSpaceTimeFourier
          (fun z => η z.2 * periodLiftTimePolynomial L s v z) σ u =
      (Real.sqrt (L⁻¹ ^ n) : ℂ) *
        ∑ k ∈ s, periodLiftH7Kernel (periodLiftSpatialFourier η) σ u (gridPoint (2 * Real.pi / L) k) *
          (periodLiftH7Damp σ (gridPoint (2 * Real.pi / L) k) * angularFourier (v k) σ) := by
  let S := (Real.sqrt (L⁻¹ ^ n) : ℂ)
  let kfreq (k : Grid n) := gridPoint (2 * Real.pi / L) k
  let T (k : Grid n) (t : ℝ) := Complex.exp (↑(-(σ*t)) * Complex.I) * v k t
  let X (k : Grid n) (x : Coordinates n) := periodLiftCharacter (kfreq k - u) x * η x
  have hT (k : Grid n) (hk : k ∈ s) : Integrable (T k) := by
    have hP : Continuous (fun t : ℝ => Complex.exp (↑(-(σ*t)) * Complex.I)) := by fun_prop
    refine (hv k hk).norm.mono' (hP.measurable.aestronglyMeasurable.mul
      (hv k hk).aestronglyMeasurable) (.of_forall fun t => ?_)
    simp only [T, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]
  have hTInt (k : Grid n) : (∫ t, T k t) = angularFourier (v k) σ :=
    (angularFourier_integral (v k) σ).symm
  have hX (k : Grid n) : Integrable (X k) := by
    refine hη.norm.mono' ((periodLiftCharacter_continuous _).measurable.aestronglyMeasurable.mul
      hη.aestronglyMeasurable) (.of_forall fun x => ?_)
    simp only [X, norm_mul, periodLiftCharacter_norm, one_mul, le_rfl]
  have hProd (k : Grid n) (hk : k ∈ s) :
      Integrable (fun z : ℝ × Coordinates n => T k z.1 * X k z.2)
        ((volume : Measure ℝ).prod volume) :=
    (hT k hk).mul_prod (hX k)
  have he (z : ℝ × Coordinates n) : Complex.exp (↑(-(σ*z.1)) * Complex.I) *
      (periodLiftCharacter (-u) z.2 * (η z.2 * periodLiftTimePolynomial L s v z)) =
      S * ∑ k ∈ s, T k z.1 * X k z.2 := by
    unfold periodLiftTimePolynomial S
    simp only [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have h := periodLiftCharacter_mul (-u) (kfreq k) z.2
    rw [neg_add_eq_sub] at h
    simp only [T, X]
    change Complex.exp (↑(-(σ*z.1)) * Complex.I) * periodLiftCharacter (-u) z.2 * η z.2 *
        (Real.sqrt (L⁻¹ ^ n) : ℂ) * v k z.1 * periodLiftCharacter (kfreq k) z.2 = _
    rw [← h]
    ring
  unfold periodLiftAngularSpaceTimeFourier
  simp_rw [he]
  rw [integral_const_mul, integral_finset_sum s hProd]
  simp_rw [integral_prod_mul, hTInt, ← mul_assoc, periodLiftH7Kernel_mul_damp]
  change periodLiftH7Damp σ u * S * (∑ k ∈ s, angularFourier (v k) σ *
      periodLiftSpatialFourier η (kfreq k - u)) =
    S * ∑ k ∈ s, periodLiftH7Damp σ u * periodLiftSpatialFourier η (kfreq k - u) *
      angularFourier (v k) σ
  rw [mul_comm (periodLiftH7Damp σ u) S, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end PAM4D
