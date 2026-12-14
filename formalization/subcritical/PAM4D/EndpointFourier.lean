import PAM4D.EndpointSmoothing
import PAM4D.HeatFourier
import PAM4D.Tagged

/-!
# Fourier multiplier for actual endpoint smoothing

This calculation applies to finite endpoint measures with a bounded
complex amplitude, including the singular diagonal parts of cumulants.
-/

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

variable (L : ℝ) [Fact (0 < L)]

theorem compactTorusCharacter_add (k : Grid 4) (x y : PAMTorus L) :
    compactTorusCharacter L k (x + y) = compactTorusCharacter L k x * compactTorusCharacter L k y := by
  rw [← torusProjection4_representative L x, ← torusProjection4_representative L y]
  have h (u v : Coordinates 4) : torusProjection4 L (u + v) = torusProjection4 L u + torusProjection4 L v := by
    funext j
    exact AddCircle.coe_add L (u j) (v j)
  rw [← h, compactTorusCharacter_projection, spatialCharacter_add]
  simp only [compactTorusCharacter_projection]

theorem compactTorusHeat4_shifted_fourierMultiplier {t : ℝ} (ht : 0 < t)
    (k : Grid 4) (y : PAMTorus L) :
    (∫ x : PAMTorus L, (compactTorusHeat4 L t (x - y) : ℂ) * compactTorusCharacter L k x) =
      Complex.exp (-((t * squareSum (periodicFrequency L k) : ℝ) : ℂ)) * compactTorusCharacter L k y := by
  let e : PAMTorus L ≃ᵐ PAMTorus L := MeasurableEquiv.addLeft y
  have hMP : MeasurePreserving e volume volume :=
    volume_preserving_pi fun j ↦ measurePreserving_add_left volume (y j)
  let f (x : PAMTorus L) := (compactTorusHeat4 L t (x - y) : ℂ) * compactTorusCharacter L k x
  change (∫ x, f x) = _
  rw [← hMP.integral_comp' f]
  simp only [f, e, MeasurableEquiv.coe_addLeft, add_sub_cancel_left,
    compactTorusCharacter_add L k]
  calc
    _ = ∫ x : PAMTorus L, ((compactTorusHeat4 L t x : ℂ) * compactTorusCharacter L k x) *
        compactTorusCharacter L k y := integral_congr_ae (.of_forall fun x ↦ by ring)
    _ = _ := by rw [integral_mul_const, compactTorusHeat4_fourierMultiplier L ht k]

/-- Product of the endpoint characters in a prescribed slot order. -/
def compactEndpointFourierTest4 {n : ℕ} (k : Fin n → Grid 4) (x : Fin n → PAMTorus L) : ℂ :=
  ∏ j, compactTorusCharacter L (k j) (x j)

theorem compactEndpointMeasureSmoothing4_fourierMultiplier_integrable {n : ℕ} {t : ℝ} (ht : 0 < t)
    (μ : Measure (Fin n → PAMTorus L)) [IsFiniteMeasure μ]
    (F : (Fin n → PAMTorus L) → ℂ) (hF : Measurable F) {B : ℝ} (hB : ∀ y, ‖F y‖ ≤ B)
    (k : Fin n → Grid 4) :
    Integrable (fun x ↦ compactEndpointMeasureSmoothing4 L t μ F x * compactEndpointFourierTest4 L k x) ∧
    (∫ x, compactEndpointMeasureSmoothing4 L t μ F x * compactEndpointFourierTest4 L k x) =
      (∏ j, Complex.exp (-((t * squareSum (periodicFrequency L (k j)) : ℝ) : ℂ))) *
        ∫ y, F y * compactEndpointFourierTest4 L k y ∂μ := by
  let Z := Fin n → PAMTorus L
  let p (x : PAMTorus L) := (compactTorusHeat4 L t x : ℂ)
  let J := compactEndpointFourierTest4 L k
  let K (x y : Z) := ∏ j, p (x j - y j)
  let G (q : Z × Z) := K q.1 q.2 * J q.1 * F q.2
  have hJ : Measurable J := Finset.measurable_prod _ fun j _ ↦
    (compactTorusCharacter_measurable L _).comp (measurable_pi_apply j)
  have hJ₁ (x : Z) : ‖J x‖ = 1 := by simp [J, compactEndpointFourierTest4, norm_prod, compactTorusCharacter_norm]
  have hK : Measurable (Function.uncurry K) := Finset.measurable_prod _ fun j _ ↦
    (Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L t)).comp
      (((measurable_pi_apply j).comp measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd))
  obtain ⟨C,hC,hHeat⟩ := periodHeat4Real_uniform
  let D := C * (t⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hKBound (x y : Z) : ‖K x y‖ ≤ D ^ n := by
    rw [show K x y = ∏ j, p (x j - y j) from rfl, norm_prod]
    have h := Finset.prod_le_prod (s := (univ : Finset (Fin n))) (g := fun _ ↦ D)
      (fun j _ ↦ norm_nonneg (p (x j - y j))) (fun j _ ↦ by
        change ‖(compactTorusHeat4 L t (x j - y j) : ℂ)‖ ≤ D
        rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 L t (x j - y j) from
          periodHeat4Real_nonneg _ _ _)]
        exact hHeat (show 0 < L from Fact.out) ht _)
    simpa only [prod_const, card_univ, Fintype.card_fin] using h
  have hGM : Measurable G := (hK.mul (hJ.comp measurable_fst)).mul (hF.comp measurable_snd)
  have hGI : Integrable G ((volume : Measure Z).prod μ) := by
    apply memLp_one_iff_integrable.mp (MemLp.of_bound hGM.aestronglyMeasurable (D ^ n * B) ?_)
    refine .of_forall fun q ↦ ?_
    simp only [G, norm_mul, hJ₁, mul_one]
    exact mul_le_mul (hKBound _ _) (hB _) (norm_nonneg _) (pow_nonneg hD _)
  have hM (y : Z) : (∫ x : Z, K x y * J x) =
      (∏ j, Complex.exp (-((t * squareSum (periodicFrequency L (k j)) : ℝ) : ℂ))) * J y := by
    calc
      _ = ∫ x : Z, ∏ j, p (x j - y j) * compactTorusCharacter L (k j) (x j) := by
        simp only [K, J, compactEndpointFourierTest4, prod_mul_distrib]
      _ = ∏ j, ∫ x : PAMTorus L, p (x - y j) * compactTorusCharacter L (k j) x :=
        integral_fintype_prod_eq_prod (Fin n) (fun j x ↦ p (x - y j) * compactTorusCharacter L (k j) x)
      _ = _ := by
        simp only [p, compactTorusHeat4_shifted_fourierMultiplier L ht, prod_mul_distrib, J, compactEndpointFourierTest4]
  have hEq (x : Z) : compactEndpointMeasureSmoothing4 L t μ F x * J x = ∫ y : Z, G (x,y) ∂μ := by
    change (∫ y, K x y * F y ∂μ) * J x = ∫ y, K x y * J x * F y ∂μ
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  refine ⟨hGI.integral_prod_left.congr (.of_forall fun x ↦ (hEq x).symm), ?_⟩
  calc
    _ = ∫ x : Z, ∫ y : Z, G (x,y) ∂μ := integral_congr_ae (.of_forall hEq)
    _ = ∫ y : Z, ∫ x : Z, G (x,y) ∂volume ∂μ := integral_integral_swap hGI
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun y ↦ ?_
      change (∫ x : Z, (K x y * J x) * F y) = _
      rw [integral_mul_const, hM]
      ring

theorem compactEndpointMeasureSmoothing4_fourierMultiplier {n : ℕ} {t : ℝ} (ht : 0 < t)
    (μ : Measure (Fin n → PAMTorus L)) [IsFiniteMeasure μ]
    (F : (Fin n → PAMTorus L) → ℂ) (hF : Measurable F) {B : ℝ} (hB : ∀ y, ‖F y‖ ≤ B)
    (k : Fin n → Grid 4) :
    (∫ x, compactEndpointMeasureSmoothing4 L t μ F x * compactEndpointFourierTest4 L k x) =
      (∏ j, Complex.exp (-((t * squareSum (periodicFrequency L (k j)) : ℝ) : ℂ))) *
        ∫ y, F y * compactEndpointFourierTest4 L k y ∂μ :=
  (compactEndpointMeasureSmoothing4_fourierMultiplier_integrable L ht μ F hF hB k).2

omit [Fact (0 < L)] in
private theorem periodicFrequency_neg_mode (k : Grid 4) : periodicFrequency L (-k) = -periodicFrequency L k := by
  funext j
  simp [periodicFrequency, gridPoint]

private theorem compactTorusCharacter_neg_mul (k : Grid 4) (x : PAMTorus L) :
    compactTorusCharacter L (-k) x * compactTorusCharacter L k x = 1 := by
  simp only [compactTorusCharacter, periodicFrequency_neg_mode, spatialCharacter, Pi.neg_apply, neg_mul,
    Complex.ofReal_neg, sum_neg_distrib]
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  ring

/-- Test the two slots with opposite Fourier modes in the prescribed order. -/
def taggedCovarianceFourierModes (k l : Grid 4) : Fin 4 → Grid 4 := ![k,l,-k,-l]

@[simp] theorem taggedCovarianceFourierModes_zero (k l : Grid 4) : taggedCovarianceFourierModes k l 0 = k := rfl
@[simp] theorem taggedCovarianceFourierModes_one (k l : Grid 4) : taggedCovarianceFourierModes k l 1 = l := rfl
@[simp] theorem taggedCovarianceFourierModes_two (k l : Grid 4) : taggedCovarianceFourierModes k l 2 = -k := rfl
@[simp] theorem taggedCovarianceFourierModes_three (k l : Grid 4) : taggedCovarianceFourierModes k l 3 = -l := rfl

omit [Fact (0 < L)] in
private theorem taggedCovarianceFourierModes_heat_prod (t : ℝ) (k l : Grid 4) :
    (∏ j, Complex.exp (-((t * squareSum (periodicFrequency L (taggedCovarianceFourierModes k l j)) : ℝ) : ℂ))) =
      Complex.exp (-((2 * t * (squareSum (periodicFrequency L k) + squareSum (periodicFrequency L l)) : ℝ) : ℂ)) := by
  rw [Fin.prod_univ_four]
  simp only [taggedCovarianceFourierModes_zero, taggedCovarianceFourierModes_one, taggedCovarianceFourierModes_two,
    taggedCovarianceFourierModes_three, periodicFrequency_neg_mode]
  have hSq (x : Coordinates 4) : squareSum (-x) = squareSum x := by simp [squareSum]
  simp only [hSq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The four real heat factors act by the actual scalar used for removing
the exterior smoothing at the intermediate radius. -/
theorem taggedEndpointMeasureSmoothing4_fourierMultiplier {t : ℝ} (ht : 0 < t)
    (μ : Measure (Fin 4 → PAMTorus L)) [IsFiniteMeasure μ]
    (F : (Fin 4 → PAMTorus L) → ℂ) (hF : Measurable F) {B : ℝ} (hB : ∀ y, ‖F y‖ ≤ B)
    (k l : Grid 4) :
    let J := compactEndpointFourierTest4 L (taggedCovarianceFourierModes k l)
    (∫ x, compactEndpointMeasureSmoothing4 L t μ F x * J x) =
      Complex.exp (-((2 * t * (squareSum (periodicFrequency L k) + squareSum (periodicFrequency L l)) : ℝ) : ℂ)) *
        ∫ y, F y * J y ∂μ := by
  have h := compactEndpointMeasureSmoothing4_fourierMultiplier L ht μ F hF hB (taggedCovarianceFourierModes k l)
  rwa [taggedCovarianceFourierModes_heat_prod] at h

/-- The diagonal contributes exactly the common translation volume to
the mixed covariance Fourier coefficient. -/
theorem taggedEndpointFourier_fullDiagonal (k l : Grid 4) :
    (∫ y, compactEndpointFourierTest4 L (taggedCovarianceFourierModes k l) y ∂compactFullDiagonal4 4 L) =
      (L ^ 4 : ℝ) := by
  let J := compactEndpointFourierTest4 L (taggedCovarianceFourierModes k l)
  have hJ : Measurable J := Finset.measurable_prod _ fun j _ ↦
    (compactTorusCharacter_measurable L _).comp (measurable_pi_apply j)
  have hm : Measurable (fun x : PAMTorus L ↦ fun _ : Fin 4 ↦ x) := measurable_pi_lambda _ fun _ ↦ measurable_id
  have hE (x : PAMTorus L) : J (fun _ ↦ x) = 1 := by
    simp only [J, compactEndpointFourierTest4, Fin.prod_univ_four, taggedCovarianceFourierModes_zero,
      taggedCovarianceFourierModes_one, taggedCovarianceFourierModes_two, taggedCovarianceFourierModes_three]
    calc
      _ = (compactTorusCharacter L (-k) x * compactTorusCharacter L k x) *
          (compactTorusCharacter L (-l) x * compactTorusCharacter L l x) := by ring
      _ = _ := by simp only [compactTorusCharacter_neg_mul, mul_one]
  change (∫ y, J y ∂compactFullDiagonal4 4 L) = _
  rw [compactFullDiagonal4, integral_map hm.aemeasurable hJ.aestronglyMeasurable]
  simp_rw [hE, integral_const, Measure.real_def, torusVolume4,
    ENNReal.toReal_ofReal (show 0 ≤ L ^ 4 by positivity), Complex.real_smul, mul_one]

/-- Removal of the actual four exterior heat factors at the selected scale.
The diagonal is subtracted with the same smoothing and the same volume
normalization as the two-slot covariance. -/
theorem taggedEndpointFourier_remove_smoothing {ε ρ Ω δ : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ)
    (hΩ : 0 < Ω) (hΩε : Ω ≤ ε⁻¹) (hδ : 0 < δ) (k l : Grid 4)
    (hq : squareSum (periodicFrequency L k) + squareSum (periodicFrequency L l) ≤ Ω ^ 2)
    (μ : Measure (Fin 4 → PAMTorus L)) [IsFiniteMeasure μ]
    (F : (Fin 4 → PAMTorus L) → ℂ) (hF : Measurable F) {B : ℝ} (hB : ∀ y, ‖F y‖ ≤ B) (lead : ℂ) :
    let r := taggedFourierRadius ε ρ Ω
    let t := δ * r ^ 2
    let J := compactEndpointFourierTest4 L (taggedCovarianceFourierModes k l)
    let S := compactEndpointMeasureSmoothing4 L t μ F
    let D := compactEndpointMeasureSmoothing4 L t (compactFullDiagonal4 4 L) (fun _ ↦ lead)
    ‖(∫ y, F y * J y ∂μ) - lead * (L ^ 4 : ℝ)‖ ≤ Real.exp (2 * δ) * (∫ x, ‖S x - D x‖) := by
  let r := taggedFourierRadius ε ρ Ω
  let t := δ * r ^ 2
  let J := compactEndpointFourierTest4 L (taggedCovarianceFourierModes k l)
  let S := compactEndpointMeasureSmoothing4 L t μ F
  let D := compactEndpointMeasureSmoothing4 L t (compactFullDiagonal4 4 L) (fun _ ↦ lead)
  let q := squareSum (periodicFrequency L k) + squareSum (periodicFrequency L l)
  let c := Complex.exp (-((2 * t * q : ℝ) : ℂ))
  have hr : 0 < r := lt_min (hε.trans_le hερ) (hε.trans_le (le_max_left _ _))
  have ht : 0 < t := by dsimp [t]; positivity
  have hS : Integrable (fun x ↦ S x * J x) := (compactEndpointMeasureSmoothing4_fourierMultiplier_integrable L ht μ F hF hB
    (taggedCovarianceFourierModes k l)).1
  have hD : Integrable (fun x ↦ D x * J x) := (compactEndpointMeasureSmoothing4_fourierMultiplier_integrable L ht (compactFullDiagonal4 4 L)
    (fun _ ↦ lead) measurable_const (fun _ ↦ le_rfl) (taggedCovarianceFourierModes k l)).1
  have hEqS : (∫ x, S x * J x) = c * (∫ y, F y * J y ∂μ) :=
    taggedEndpointMeasureSmoothing4_fourierMultiplier L ht μ F hF hB k l
  have hEqD : (∫ x, D x * J x) = c * (lead * (L ^ 4 : ℝ)) := by
    have h := taggedEndpointMeasureSmoothing4_fourierMultiplier L ht (compactFullDiagonal4 4 L)
      (fun _ ↦ lead) measurable_const (fun _ ↦ le_rfl) k l
    change (∫ x, D x * J x) = c * (∫ y, lead * J y ∂compactFullDiagonal4 4 L) at h
    rw [integral_const_mul, taggedEndpointFourier_fullDiagonal] at h
    exact h
  have hI : (∫ x, (S x - D x) * J x) = c * ((∫ y, F y * J y ∂μ) - lead * (L ^ 4 : ℝ)) := by
    simp only [sub_mul]
    rw [integral_sub hS hD, hEqS, hEqD, mul_sub]
  have hNormJ (x : Fin 4 → PAMTorus L) : ‖J x‖ = 1 := by
    simp [J, compactEndpointFourierTest4, norm_prod, compactTorusCharacter_norm]
  have hNorm := norm_integral_le_integral_norm (μ := volume) (fun x ↦ (S x - D x) * J x)
  simp_rw [hI, norm_mul, hNormJ, mul_one, c, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at hNorm
  have hExp : Real.exp (2 * t * q) * Real.exp (-(2 * t * q)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hCost : Real.exp (2 * t * q) ≤ Real.exp (2 * δ) := by
    simpa only [t, r, mul_assoc] using taggedFourier_unsmoothing_bound hδ.le hε hερ hΩ hΩε hq
  change ‖(∫ y, F y * J y ∂μ) - lead * (L ^ 4 : ℝ)‖ ≤ Real.exp (2 * δ) * ∫ x, ‖S x - D x‖
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hCost (integral_nonneg fun _ ↦ norm_nonneg _))
  have h := mul_le_mul_of_nonneg_left hNorm (Real.exp_nonneg (2 * t * q))
  simpa only [← mul_assoc, hExp, one_mul] using h

/-- Continue the physical four-endpoint estimate after removing smoothing.
The drift is the tested raw derivative along the rest of the clock. -/
theorem taggedEndpointFourier_terminal {ε ρ Ω δ h C tail : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ)
    (hρ : ρ ≤ 1) (hΩ : 1 ≤ Ω) (hΩε : Ω ≤ ε⁻¹) (hδ : 0 < δ) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (htail : 0 ≤ tail) (k l : Grid 4)
    (hq : squareSum (periodicFrequency L k) + squareSum (periodicFrequency L l) ≤ Ω ^ 2)
    (μ : ℝ → Measure (Fin 4 → PAMTorus L)) [∀ t, IsFiniteMeasure (μ t)]
    (F : ℝ → (Fin 4 → PAMTorus L) → ℂ) (hF : ∀ t, Measurable (F t))
    (hB : ∀ t, ∃ B, ∀ y, ‖F t y‖ ≤ B) (lead : ℂ) (D : ℝ → ℂ) :
    let r := taggedFourierRadius ε ρ Ω
    let start := Real.log (r / ε)
    let finish := Real.log (ρ / ε) + tail
    let S := compactEndpointMeasureSmoothing4 L (δ * r ^ 2) (μ start) (F start)
    let G := compactEndpointMeasureSmoothing4 L (δ * r ^ 2) (compactFullDiagonal4 4 L) (fun _ ↦ lead)
    let J := compactEndpointFourierTest4 L (taggedCovarianceFourierModes k l)
    let raw := fun t ↦ ∫ y, F t y * J y ∂μ t
    (∫ x, ‖S x - G x‖) ≤ C * L ^ 4 * (h ^ 2 + h * (ε / r) ^ 2) →
    ContinuousOn raw (Icc start finish) →
    (∀ t ∈ Ico start finish, HasDerivWithinAt raw (D t) (Icc start finish) t) →
    (∀ t ∈ Ico start finish, ‖D t‖ ≤ C * L ^ 4 * h ^ 2) →
    ‖raw finish - lead * (L ^ 4 : ℝ)‖ ≤
      (Real.exp (2 * δ) * C * (1 + tail + ρ⁻¹ ^ 2)) * L ^ 4 *
        (h ^ 2 * (1 + Real.log Ω) + h * ε ^ 2 * Ω ^ 2) := by
  intro r start finish S G J raw hs hc hd hb
  have hΩ₀ : 0 < Ω := zero_lt_one.trans_le hΩ
  obtain ⟨B,hBound⟩ := hB start
  have hi := taggedEndpointFourier_remove_smoothing L hε hερ hΩ₀ hΩε hδ k l hq
    (μ start) (F start) (hF start) hBound lead
  change ‖raw start - lead * (L ^ 4 : ℝ)‖ ≤ Real.exp (2 * δ) * (∫ x, ‖S x - G x‖) at hi
  have hInit : ‖raw start - lead * (L ^ 4 : ℝ)‖ ≤
      (Real.exp (2 * δ) * C) * L ^ 4 * (h ^ 2 + h * (ε / r) ^ 2) := by
    refine (hi.trans (mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _))).trans_eq ?_
    ring
  have hD (t : ℝ) (ht : t ∈ Ico start finish) :
      ‖D t‖ ≤ (Real.exp (2 * δ) * C) * L ^ 4 * h ^ 2 := by
    have hexp : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
    have hC' := mul_le_mul_of_nonneg_right hexp hC
    rw [one_mul] at hC'
    exact (hb t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (by positivity)) (sq_nonneg _))
  exact taggedFourier_terminal_error hε hερ hρ hΩ hh (by positivity) htail hInit hc hd hD

end PAM4D
