import PAM4D.Heat
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PAM4D

def heatWeight (r : ℝ) (P : ℕ) (x : Coordinates 4) : ℝ :=
  (1 + Real.sqrt (squareSum x) / r) ^ P

theorem heatWeight_nonneg {r : ℝ} (hr : 0 ≤ r) (P : ℕ) (x : Coordinates 4) :
    0 ≤ heatWeight r P x := by unfold heatWeight; positivity

theorem heatWeight_measurable (r : ℝ) (P : ℕ) : Measurable (heatWeight r P) := by
  unfold heatWeight squareSum
  fun_prop

private theorem pow_weighted_by_exponential {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (P : ℕ) :
    (1 + q) ^ P ≤ (1 + ((P : ℝ) + 1) / a) ^ P * Real.exp (a * q) := by
  let D := 1 + ((P : ℝ) + 1) / a
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hbound : 1 + q ≤ D * Real.exp (q / D) := by
    calc
      _ ≤ D + q := add_le_add_right hD₁ _
      _ = D * (q / D + 1) := by field_simp [hD.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hD.le
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + q) hbound P
  rw [mul_pow, ← Real.exp_nat_mul] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hPa : (P : ℝ) ≤ a * D := by
    have hid : a * D = a + (P : ℝ) + 1 := by
      dsimp [D]
      field_simp [ha.ne']
      ring
    rw [hid]
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hD]
  nlinarith only [mul_le_mul_of_nonneg_right hPa hq]

private theorem heatWeight_bound {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (P : ℕ) (x : Coordinates 4) :
    heatWeight r P x ≤ ((1 + r⁻¹) ^ P * (1 + ((P : ℝ) + 1) / a) ^ P) *
      Real.exp (a * squareSum x) := by
  let q := squareSum x
  have hq := squareSum_nonneg x
  have hroot : Real.sqrt q ≤ 1 + q := by
    have h := Real.sq_sqrt hq
    nlinarith only [h, sq_nonneg (Real.sqrt q - 1 / 2)]
  have hbound : 1 + Real.sqrt q / r ≤ (1 + r⁻¹) * (1 + q) := by
    have h := mul_le_mul_of_nonneg_right hroot (inv_nonneg.mpr hr.le)
    rw [div_eq_mul_inv]
    nlinarith only [h, hq]
  unfold heatWeight
  calc
    _ ≤ ((1 + r⁻¹) * (1 + q)) ^ P := pow_le_pow_left₀ (by positivity) hbound P
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_weighted_by_exponential ha hq P) (by positivity)

theorem euclideanHeat4_weight_integrable {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (P : ℕ) :
    Integrable (fun x => heatWeight r P x * euclideanHeat4 t x) := by
  let a := 1 / (8 * t)
  let C := (1 + r⁻¹) ^ P * (1 + ((P : ℝ) + 1) / a) ^ P * ((4 * Real.pi * t) ^ 2)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ((gaussianProfile_integrable (n := 4) ha).const_mul C).mono' ?_ ?_
  · exact ((heatWeight_measurable r P).mul (euclideanHeat4_measurable t)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (heatWeight_nonneg hr.le P x) (euclideanHeat4_nonneg t x))]
    have h := mul_le_mul_of_nonneg_right (heatWeight_bound hr ha P x) (euclideanHeat4_nonneg t x)
    refine h.trans_eq ?_
    unfold euclideanHeat4 gaussianProfile C
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    dsimp [a]
    ring

private theorem heatWeight_scaled (P : ℕ) {a r : ℝ} (ha : 0 < a) (x : Coordinates 4) :
    heatWeight (r / a) P (a⁻¹ • x) = heatWeight r P x := by
  unfold heatWeight
  rw [squareSum_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ha.le)]
  congr 2
  rw [div_div_eq_mul_div, mul_comm, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

private theorem heatWeight_compare (P : ℕ) {r : ℝ} (hr : 0 < r) (x : Coordinates 4) :
    heatWeight r P x ≤ (1 + r⁻¹) ^ P * heatWeight 1 P x := by
  have hc : 0 ≤ Real.sqrt (squareSum x) := Real.sqrt_nonneg _
  have hmul := mul_nonneg hc (inv_nonneg.mpr hr.le)
  unfold heatWeight
  rw [div_one, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_eq_mul_inv]
  nlinarith only [hc, hmul, inv_nonneg.mpr hr.le]

/-- Euclidean Gaussian moments with the spatial weight of the RG norm.
Only the natural weight exponent is fixed, and the bound is uniform in
both the radius and heat time. -/
theorem euclideanHeat4_weight_moment (P : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {r t : ℝ}, 0 < r → 0 < t →
      (∫ x, heatWeight r P x * euclideanHeat4 t x) ≤ C * (1 + Real.sqrt t / r) ^ P := by
  let C := ∫ x, heatWeight 1 P x * euclideanHeat4 1 x
  refine ⟨C, integral_nonneg (fun x => mul_nonneg (heatWeight_nonneg zero_le_one P x)
    (euclideanHeat4_nonneg 1 x)), ?_⟩
  intro r t hr ht
  let a := Real.sqrt t
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have har := div_pos hr ha
  let f := fun y => heatWeight (r / a) P y * euclideanHeat4 1 y
  have hnorm (x : Coordinates 4) : euclideanHeat4 t x = t⁻¹ ^ 2 * euclideanHeat4 1 (a⁻¹ • x) := by
    rw [euclideanHeat4_scale ht, euclideanHeat4, gaussianProfile, mul_one]
    have hconst : ((4 * Real.pi * t) ^ 2)⁻¹ = t⁻¹ ^ 2 * ((4 * Real.pi) ^ 2)⁻¹ := by
      rw [mul_pow, mul_inv, inv_pow, mul_comm]
    rw [hconst, mul_assoc]
    congr 2
    dsimp [a]
    ring
  have hexact (x : Coordinates 4) : heatWeight r P x * euclideanHeat4 t x =
      t⁻¹ ^ 2 * f (a⁻¹ • x) := by
    rw [hnorm, ← heatWeight_scaled P ha x]
    dsimp [f]
    ring
  have hdim : Module.finrank ℝ (Coordinates 4) = 4 := by simp [Coordinates, Module.finrank_pi]
  have ha4 : a ^ 4 = t ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt ht.le]
  have hInv : t⁻¹ ^ 2 * t ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
  calc
    _ = ∫ y, f y := by
      simp_rw [hexact]
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f ha.le, hdim, ha4,
        smul_eq_mul, ← mul_assoc, hInv, one_mul]
    _ ≤ ∫ y, (1 + (r / a)⁻¹) ^ P * (heatWeight 1 P y * euclideanHeat4 1 y) := by
      refine integral_mono (euclideanHeat4_weight_integrable har zero_lt_one P)
        ((euclideanHeat4_weight_integrable zero_lt_one zero_lt_one P).const_mul _) ?_
      intro y
      change heatWeight (r / a) P y * euclideanHeat4 1 y ≤
        (1 + (r / a)⁻¹) ^ P * (heatWeight 1 P y * euclideanHeat4 1 y)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (heatWeight_compare P har y) (euclideanHeat4_nonneg 1 _)
    _ = _ := by rw [integral_const_mul, inv_div, mul_comm]

def periodHeatWeight (L r : ℝ) (P : ℕ) (x : Coordinates 4) : ℝ≥0∞ :=
  ⨅ k : Grid 4, ENNReal.ofReal (heatWeight r P (x + gridPoint L k))

/-- The same moment estimate for the actual periodized heat kernel on a
fundamental cell, with the periodic distance obtained by minimizing over lifts. -/
theorem periodHeat4_weight_moment (P : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L r t : ℝ}, 0 < L → 0 < r → 0 < t →
      (∫⁻ x in periodCell L, periodHeatWeight L r P x * periodHeat4 L t x) ≤
        ENNReal.ofReal (C * (1 + Real.sqrt t / r) ^ P) := by
  obtain ⟨C, hC, hbound⟩ := euclideanHeat4_weight_moment P
  refine ⟨C, hC, ?_⟩
  intro L r t hL hr ht
  have hf : Measurable (fun x => ENNReal.ofReal (euclideanHeat4 t x)) := by
    unfold euclideanHeat4 squareSum
    fun_prop
  have hunfold := lintegral_periodize_weighted_le hL (periodHeatWeight L r P)
    (fun x => ENNReal.ofReal (heatWeight r P x)) _ (heatWeight_measurable r P).ennreal_ofReal hf
    (fun x k => iInf_le (fun j : Grid 4 => ENNReal.ofReal (heatWeight r P (x + gridPoint L j))) k)
  refine hunfold.trans ?_
  simp_rw [← ENNReal.ofReal_mul (heatWeight_nonneg hr.le P _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (euclideanHeat4_weight_integrable hr ht P)
    (Filter.Eventually.of_forall fun x => mul_nonneg (heatWeight_nonneg hr.le P x)
      (euclideanHeat4_nonneg t x))]
  exact ENNReal.ofReal_le_ofReal (hbound hr ht)

end PAM4D
