import PAM4D.Torus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def spatialCharacter (ξ x : Coordinates 4) : ℂ :=
  Complex.exp (-Complex.I * (∑ j : Fin 4, ((ξ j * x j : ℝ) : ℂ)))

theorem spatialCharacter_norm (ξ x : Coordinates 4) : ‖spatialCharacter ξ x‖ = 1 := by
  rw [spatialCharacter, Complex.norm_exp, ← Complex.ofReal_sum]
  simp [Complex.mul_re]

theorem spatialCharacter_measurable (ξ : Coordinates 4) : Measurable (spatialCharacter ξ) := by
  unfold spatialCharacter
  fun_prop

/-- With the manuscript's Fourier convention, the Gaussian heat kernel has
the multiplier `exp (-t |ξ|²)`, with no additional normalization. -/
theorem euclideanHeat4_fourierMultiplier {t : ℝ} (ht : 0 < t) (ξ : Coordinates 4) :
    (∫ x : Coordinates 4, (euclideanHeat4 t x : ℂ) * spatialCharacter ξ x) =
      Complex.exp (-((t * squareSum ξ : ℝ) : ℂ)) := by
  let a : ℂ := 1 / (4 * (t : ℂ))
  let c : Fin 4 → ℂ := fun j => -Complex.I * (ξ j : ℂ)
  let pref := ((((4 * Real.pi * t) ^ 2)⁻¹ : ℝ) : ℂ)
  have hRe : 0 < a.re := by
    have hid : a = ((1 / (4 * t) : ℝ) : ℂ) := by push_cast; rfl
    rw [hid, Complex.ofReal_re]
    positivity
  have hf (x : Coordinates 4) : (euclideanHeat4 t x : ℂ) * spatialCharacter ξ x =
      pref * Complex.exp (-a * ∑ j : Fin 4, (x j : ℂ) ^ 2 + ∑ j : Fin 4, c j * (x j : ℂ)) := by
    unfold euclideanHeat4 spatialCharacter squareSum pref a c
    push_cast
    rw [mul_assoc, ← Complex.exp_add, Finset.mul_sum]
    congr 2
    ring
  have hc : (∑ j : Fin 4, c j ^ 2) = -((squareSum ξ : ℝ) : ℂ) := by
    rw [squareSum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_pow, show c i ^ 2 = Complex.I ^ 2 * (ξ i : ℂ) ^ 2 by simp [c, mul_pow]]
    rw [Complex.I_sq, neg_one_mul]
  simp_rw [hf]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sum_add hRe, hc, Fintype.card_fin]
  have hp : ((4 : ℕ) : ℂ) / 2 = ((2 : ℕ) : ℂ) := by norm_num
  rw [hp, Complex.cpow_natCast]
  have hexp : -↑(squareSum ξ) / (4 * a) = -↑(t * squareSum ξ) := by
    dsimp [a]
    push_cast
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp [htC]
    ring
  rw [hexp, ← mul_assoc]
  have hconst : pref * ((Real.pi : ℂ) / a) ^ 2 = 1 := by
    dsimp [pref, a]
    push_cast
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [htC, hπC]
    ring
  rw [hconst, one_mul]

def periodicFrequency (L : ℝ) (k : Grid 4) : Coordinates 4 := gridPoint (2 * Real.pi / L) k

theorem spatialCharacter_add (ξ x y : Coordinates 4) :
    spatialCharacter ξ (x + y) = spatialCharacter ξ x * spatialCharacter ξ y := by
  unfold spatialCharacter
  simp only [Pi.add_apply, mul_add, Complex.ofReal_add, Finset.sum_add_distrib, Complex.exp_add]

theorem spatialCharacter_period {L : ℝ} (hL : L ≠ 0) (k n : Grid 4) :
    spatialCharacter (periodicFrequency L k) (gridPoint L n) = 1 := by
  unfold spatialCharacter
  let j : ℤ := ∑ i : Fin 4, k i * n i
  have hsum : (∑ i : Fin 4, ((periodicFrequency L k i * gridPoint L n i : ℝ) : ℂ)) =
      (2 * (Real.pi : ℂ)) * (j : ℂ) := by
    unfold j
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold periodicFrequency gridPoint
    push_cast
    have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL
    field_simp [hLC]
    ring
  rw [hsum, show -Complex.I * (2 * (Real.pi : ℂ) * (j : ℂ)) =
    ((-j : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-j)

/-- Periodization preserves the Euclidean Fourier multiplier at the
discrete frequencies of the physical torus. -/
theorem periodHeat4_fourierMultiplier {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (k : Grid 4) :
    (∫ x in periodCell L, (periodHeat4Real L t x : ℂ) * spatialCharacter (periodicFrequency L k) x) =
      Complex.exp (-((t * squareSum (periodicFrequency L k) : ℝ) : ℂ)) := by
  let ξ := periodicFrequency L k
  let f := fun x => (euclideanHeat4 t x : ℂ) * spatialCharacter ξ x
  have hf : Measurable f := (Complex.continuous_ofReal.measurable.comp
    (euclideanHeat4_measurable t)).mul (spatialCharacter_measurable ξ)
  have hfi : Integrable f := by
    apply (euclideanHeat4_integrable ht).mono' hf.aestronglyMeasurable
    filter_upwards with x
    change ‖(euclideanHeat4 t x : ℂ) * spatialCharacter ξ x‖ ≤ _
    rw [norm_mul, spatialCharacter_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (euclideanHeat4_nonneg _ _)]
  have hlift (x : Coordinates 4) (n : Grid 4) : f (x + gridPoint L n) =
      (euclideanHeat4 t (x + gridPoint L n) : ℂ) * spatialCharacter ξ x := by
    dsimp [f]
    rw [spatialCharacter_add, spatialCharacter_period hL.ne', mul_one]
  have hsum (x : Coordinates 4) : (∑' n : Grid 4, f (x + gridPoint L n)) =
      (periodHeat4Real L t x : ℂ) * spatialCharacter ξ x := by
    simp_rw [hlift]
    have hrealSum : (∑' n : Grid 4, euclideanHeat4 t (x + gridPoint L n)) = periodHeat4Real L t x := by
      change (∑' n : Grid 4, euclideanHeat4 t (x + gridPoint L n)) =
        (∑' n : Grid 4, ENNReal.ofReal (euclideanHeat4 t (x + gridPoint L n))).toReal
      rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
      exact tsum_congr fun n => (ENNReal.toReal_ofReal (euclideanHeat4_nonneg t (x + gridPoint L n))).symm
    rw [tsum_mul_right, ← Complex.ofReal_tsum, hrealSum]
  calc
    _ = ∫ x in periodCell L, ∑' n : Grid 4, f (x + gridPoint L n) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => (hsum x).symm)
    _ = ∫ x, f x := integral_complex_periodize hL hf hfi
    _ = _ := euclideanHeat4_fourierMultiplier ht ξ

def compactTorusCharacter (L : ℝ) [Fact (0 < L)] (k : Grid 4) (x : PAMTorus L) : ℂ :=
  spatialCharacter (periodicFrequency L k) (torusRepresentative4 L x)

@[simp] theorem compactTorusCharacter_projection (L : ℝ) [hL : Fact (0 < L)] (k : Grid 4) (x : Coordinates 4) :
    compactTorusCharacter L k (torusProjection4 L x) = spatialCharacter (periodicFrequency L k) x := by
  obtain ⟨j, hj⟩ := torusProjection4_eq_lift L (torusProjection4_representative L (torusProjection4 L x))
  rw [compactTorusCharacter, hj, spatialCharacter_add, spatialCharacter_period hL.out.ne', mul_one]

theorem compactTorusCharacter_measurable (L : ℝ) [Fact (0 < L)] (k : Grid 4) :
    Measurable (compactTorusCharacter L k) :=
  (spatialCharacter_measurable (periodicFrequency L k)).comp (torusRepresentative4_measurable L)

theorem compactTorusCharacter_norm (L : ℝ) [Fact (0 < L)] (k : Grid 4) (x : PAMTorus L) :
    ‖compactTorusCharacter L k x‖ = 1 := spatialCharacter_norm _ _

theorem compactTorusHeat4_fourierMultiplier (L : ℝ) [hL : Fact (0 < L)] {t : ℝ} (ht : 0 < t)
    (k : Grid 4) : (∫ x, (compactTorusHeat4 L t x : ℂ) * compactTorusCharacter L k x) =
    Complex.exp (-((t * squareSum (periodicFrequency L k) : ℝ) : ℂ)) := by
  have hm : Measurable (fun x => (compactTorusHeat4 L t x : ℂ) * compactTorusCharacter L k x) :=
    (Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L t)).mul
      (compactTorusCharacter_measurable L k)
  conv_lhs =>
    rw [← (torusProjection4_measurePreserving L).map_eq,
      integral_map (torusProjection4_measurePreserving L).measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [compactTorusHeat4_projection, compactTorusCharacter_projection]
  exact periodHeat4_fourierMultiplier hL.out ht k

end PAM4D
