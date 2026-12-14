import PAM4D.Localization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi

open scoped BigOperators ENNReal
open MeasureTheory

namespace PAM4D

noncomputable section

/-- Squared Euclidean length in coordinate form, also used on heat-kernel lifts. -/
def squareSum {n : ℕ} (x : Coordinates n) : ℝ := ∑ j : Fin n, (x j) ^ 2

theorem squareSum_nonneg {n : ℕ} (x : Coordinates n) : 0 ≤ squareSum x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem squareSum_smul {n : ℕ} (a : ℝ) (x : Coordinates n) :
    squareSum (a • x) = a ^ 2 * squareSum x := by
  simp only [squareSum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

def gaussianProfile {n : ℕ} (a : ℝ) (x : Coordinates n) : ℝ :=
  Real.exp (-a * squareSum x)

theorem gaussianProfile_le_inverseBracket {n : ℕ} {a : ℝ} (ha : 0 < a) (x : Coordinates n) :
    gaussianProfile a x ≤ (1 + 3 / a) ^ 3 * (bracketSq x)⁻¹ ^ 3 := by
  let y := squareSum x
  let C := 1 + 3 / a
  have hy : 0 ≤ y := squareSum_nonneg x
  have hC : 0 < C := by dsimp [C]; positivity
  have hCy : 1 + y ≤ C * (1 + a * y / 3) := by
    have hprod : 0 ≤ a * y / 3 := by positivity
    have hq : 0 ≤ 3 / a := by positivity
    have hid : C * (1 + a * y / 3) = 1 + y + (3 / a + a * y / 3) := by
      dsimp [C]
      field_simp [ha.ne']
      ring
    rw [hid]
    exact le_add_of_nonneg_right (add_nonneg hq hprod)
  have hbase : 1 + y ≤ C * Real.exp (a * y / 3) :=
    hCy.trans (mul_le_mul_of_nonneg_left (by
      simpa only [add_comm] using Real.add_one_le_exp (a * y / 3)) hC.le)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + y) hbase 3
  rw [mul_pow, ← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (a * y / 3) = a * y by push_cast; ring] at hp
  have hp' := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-(a * y))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hp'
  change Real.exp (-a * y) ≤ C ^ 3 * (1 + y)⁻¹ ^ 3
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa only [neg_mul, mul_comm] using hp'

/-- Uniform periodization bound for a Gaussian in dimension four. Meshes
at most one use the shifted lattice estimate; larger meshes are reduced to
the unit mesh by scaling the shift. -/
theorem gaussianProfile_lattice_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (mesh : ℝ), 0 < mesh → ∀ u : Coordinates 4,
      (∑' k : Grid 4, ENNReal.ofReal (gaussianProfile a (gridPoint mesh k - u))) ≤
        C * (1 + ENNReal.ofReal (mesh⁻¹ ^ 4)) := by
  obtain ⟨B, hB, hgrid⟩ := normalized_shifted_lattice (n := 4) (s := 6) (bound := 1)
    (by norm_num) (by norm_num)
  let D := ENNReal.ofReal ((1 + 3 / a) ^ 3)
  refine ⟨D * B, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB, ?_⟩
  have hsmall (mesh : ℝ) (hm : 0 < mesh) (hm₁ : mesh ≤ 1) (u : Coordinates 4) :
      (∑' k : Grid 4, ENNReal.ofReal (gaussianProfile a (gridPoint mesh k - u))) ≤
        (D * B) * ENNReal.ofReal (mesh⁻¹ ^ 4) := by
    have hpoly (z : Coordinates 4) :
        ENNReal.ofReal (gaussianProfile a z) ≤ D * ENNReal.ofReal ((bracketSq z) ^ (-(6 : ℝ) / 2)) := by
      have hpos : 0 < bracketSq z := by unfold bracketSq; positivity
      rw [show -(6 : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
        Real.rpow_natCast, ← inv_pow, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + 3 / a) ^ 3)]
      exact ENNReal.ofReal_le_ofReal (gaussianProfile_le_inverseBracket ha z)
    have hnormalized := hgrid mesh hm hm₁ u
    change ENNReal.ofReal (mesh ^ 4) *
      (∑' k : Grid 4, ENNReal.ofReal ((bracketSq (gridPoint mesh k - u)) ^ (-(6 : ℝ) / 2))) ≤ B
      at hnormalized
    have hcancel : ENNReal.ofReal (mesh⁻¹ ^ 4) * ENNReal.ofReal (mesh ^ 4) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ mesh⁻¹ ^ 4), ← mul_pow,
        inv_mul_cancel₀ hm.ne', one_pow, ENNReal.ofReal_one]
    have hunscaled := mul_le_mul_left' hnormalized (ENNReal.ofReal (mesh⁻¹ ^ 4))
    rw [← mul_assoc, hcancel, one_mul] at hunscaled
    calc
      _ ≤ ∑' k : Grid 4, D * ENNReal.ofReal ((bracketSq (gridPoint mesh k - u)) ^ (-(6 : ℝ) / 2)) :=
        ENNReal.tsum_le_tsum fun k => hpoly _
      _ = _ := ENNReal.tsum_mul_left
      _ ≤ _ := by
        rw [mul_assoc, mul_comm B]
        exact mul_le_mul_left' hunscaled D
  intro mesh hm u
  by_cases hm₁ : mesh ≤ 1
  · exact (hsmall mesh hm hm₁ u).trans (mul_le_mul_left' le_add_self (D * B))
  · have hmLarge : 1 ≤ mesh := (lt_of_not_ge hm₁).le
    let shift : Coordinates 4 := mesh⁻¹ • u
    have hscale (k : Grid 4) : gridPoint mesh k - u = mesh • (gridPoint 1 k - shift) := by
      funext j
      simp [gridPoint, shift, mul_sub, ← mul_assoc, hm.ne']
    have hterm (k : Grid 4) : gaussianProfile a (gridPoint mesh k - u) ≤
        gaussianProfile a (gridPoint 1 k - shift) := by
      rw [hscale, gaussianProfile, gaussianProfile, squareSum_smul]
      apply Real.exp_le_exp.mpr
      have hsq : 1 ≤ mesh ^ 2 := one_le_pow₀ hmLarge
      have hb := mul_le_mul_of_nonneg_right hsq (squareSum_nonneg (gridPoint 1 k - shift))
      linarith only [mul_le_mul_of_nonneg_left hb ha.le]
    have hunit := hsmall 1 zero_lt_one le_rfl shift
    simp only [inv_one, one_pow, ENNReal.ofReal_one, mul_one] at hunit
    exact ((ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hterm k)).trans hunit).trans
      (le_mul_of_one_le_right' le_self_add)

/-- Euclidean heat kernel in the manuscript's Brownian convention, whose
generator is the Laplacian. -/
def euclideanHeat4 (t : ℝ) (x : Coordinates 4) : ℝ :=
  ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-squareSum x / (4 * t))

theorem euclideanHeat4_nonneg (t : ℝ) (x : Coordinates 4) : 0 ≤ euclideanHeat4 t x := by
  unfold euclideanHeat4
  positivity

private theorem gaussianProfile_eq_product {n : ℕ} (a : ℝ) (x : Coordinates n) :
    gaussianProfile a x = ∏ j : Fin n, Real.exp (-a * (x j) ^ 2) := by
  rw [gaussianProfile, squareSum, Finset.mul_sum, Real.exp_sum]

theorem gaussianProfile_integrable {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (gaussianProfile (n := n) a) := by
  have h := Integrable.fintype_prod (ι := Fin n) (f := fun (_ : Fin n) (x : ℝ) => Real.exp (-a * x ^ 2))
    (fun _ => integrable_exp_neg_mul_sq ha)
  exact h.congr (Filter.Eventually.of_forall fun x => (gaussianProfile_eq_product a x).symm)

theorem gaussianProfile_integral (n : ℕ) (a : ℝ) :
    (∫ x : Coordinates n, gaussianProfile a x) = (Real.sqrt (Real.pi / a)) ^ n := by
  calc
    _ = ∫ x : Coordinates n, ∏ j : Fin n, Real.exp (-a * (x j) ^ 2) :=
      integral_congr_ae (Filter.Eventually.of_forall (gaussianProfile_eq_product a))
    _ = _ := by
      rw [← integral_gaussian a]
      simpa only [Fintype.card_fin] using integral_fintype_prod_eq_pow (Fin n)
        (fun y : ℝ => Real.exp (-a * y ^ 2))

private theorem euclideanHeat4_eq_profile (t : ℝ) (x : Coordinates 4) :
    euclideanHeat4 t x = ((4 * Real.pi * t) ^ 2)⁻¹ * gaussianProfile (1 / (4 * t)) x := by
  unfold euclideanHeat4 gaussianProfile
  congr 2
  ring

theorem euclideanHeat4_integrable {t : ℝ} (ht : 0 < t) : Integrable (euclideanHeat4 t) := by
  have h := (gaussianProfile_integrable (n := 4) (by positivity : 0 < 1 / (4 * t))).const_mul
    (((4 * Real.pi * t) ^ 2)⁻¹)
  exact h.congr (Filter.Eventually.of_forall fun x => (euclideanHeat4_eq_profile t x).symm)

theorem euclideanHeat4_integral {t : ℝ} (ht : 0 < t) :
    (∫ x : Coordinates 4, euclideanHeat4 t x) = 1 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  simp_rw [euclideanHeat4_eq_profile]
  have hsqrt : (Real.sqrt (Real.pi / (1 / (4 * t)))) ^ (4 : ℕ) =
      (Real.pi / (1 / (4 * t))) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  rw [integral_const_mul, gaussianProfile_integral, hsqrt]
  field_simp [ht.ne', hp]
  ring

private theorem heat_square_completion {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Coordinates 4) :
    squareSum (x - y) / (4 * s) + squareSum y / (4 * t) =
      squareSum x / (4 * (s + t)) + ((s + t) / (4 * s * t)) * squareSum (y - (t / (s + t)) • x) := by
  unfold squareSum
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hs.ne', ht.ne', (add_pos hs ht).ne']
  ring

/-- Heat-semigroup composition on actual four-dimensional Euclidean kernels. -/
theorem euclideanHeat4_semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Coordinates 4) :
    (∫ y : Coordinates 4, euclideanHeat4 s (x - y) * euclideanHeat4 t y) =
      euclideanHeat4 (s + t) x := by
  let a := (s + t) / (4 * s * t)
  let pref := ((4 * Real.pi * s) ^ 2)⁻¹ * ((4 * Real.pi * t) ^ 2)⁻¹
  let z := (t / (s + t)) • x
  have ha : 0 < a := by unfold a; positivity
  have heq (y : Coordinates 4) : euclideanHeat4 s (x - y) * euclideanHeat4 t y =
      (pref * Real.exp (-squareSum x / (4 * (s + t)))) * gaussianProfile a (y - z) := by
    unfold euclideanHeat4 gaussianProfile pref a z
    have h := heat_square_completion hs ht x y
    have hexponent : -squareSum (x - y) / (4 * s) + -squareSum y / (4 * t) =
        -squareSum x / (4 * (s + t)) + -((s + t) / (4 * s * t)) * squareSum (y - (t / (s + t)) • x) := by
      rw [neg_div, neg_div, neg_div, neg_mul]
      linarith
    rw [mul_mul_mul_comm, ← Real.exp_add, hexponent, Real.exp_add]
    ring
  simp_rw [heq]
  have hsqrt : Real.sqrt (Real.pi / a) ^ (4 : ℕ) = (Real.pi / a) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  rw [integral_const_mul, integral_sub_right_eq_self (gaussianProfile a) z, gaussianProfile_integral, hsqrt]
  unfold pref a euclideanHeat4
  field_simp [hs.ne', ht.ne', (add_pos hs ht).ne', Real.pi_ne_zero]
  ring

@[simp] theorem euclideanHeat4_origin (s : ℝ) :
    euclideanHeat4 s 0 = ((4 * Real.pi * s) ^ 2)⁻¹ := by
  simp [euclideanHeat4, squareSum]

private theorem intervalIntegral_inv_shift_sq {s : ℝ} (hs : 0 < s) :
    (∫ v in (0 : ℝ)..s, ((v + s) ^ 2)⁻¹) = 1 / (2 * s) := by
  have hD (v : ℝ) (hv : v ∈ Set.uIcc (0 : ℝ) s) :
      HasDerivAt (fun y => -(y + s)⁻¹) (((v + s) ^ 2)⁻¹) v := by
    rw [Set.uIcc_of_le hs.le] at hv
    have hpos : 0 < v + s := add_pos_of_nonneg_of_pos hv.1 hs
    convert (((hasDerivAt_id v).add_const s).inv hpos.ne').neg using 1
    simp only [id_eq, one_mul, neg_div, neg_neg, one_div]
  have hcont : ContinuousOn (fun v => ((v + s) ^ 2)⁻¹) (Set.uIcc (0 : ℝ) s) := by
    refine ((continuous_id.add continuous_const).pow 2).continuousOn.inv₀ ?_
    rw [Set.uIcc_of_le hs.le]
    exact fun v hv => pow_ne_zero _ (add_pos_of_nonneg_of_pos hv.1 hs).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hcont.intervalIntegrable]
  simp only [zero_add]
  field_simp [hs.ne']
  ring

/-- Euclidean `I_r` from the upward contraction of the third cumulant.
The heat-time radius is `s = r²`. -/
theorem euclideanHeat4_tagged_I {s : ℝ} (hs : 0 < s) :
    2 * s * (∫ v in (0 : ℝ)..s, euclideanHeat4 (v + s) 0) = (16 * Real.pi ^ 2)⁻¹ := by
  simp only [euclideanHeat4_origin, mul_pow, mul_inv]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_inv_shift_sq hs]
  field_simp [hs.ne', Real.pi_ne_zero]
  ring

/-- Euclidean `J_r` from the other connector identification. The diagonal
heat value is multiplied by the unit-mass integral at each positive time. -/
theorem euclideanHeat4_tagged_J {s : ℝ} (hs : 0 < s) :
    2 * s * euclideanHeat4 s 0 * (∫ v in (0 : ℝ)..s, ∫ x : Coordinates 4, euclideanHeat4 v x) =
      (8 * Real.pi ^ 2)⁻¹ := by
  have hmass : (∫ v in (0 : ℝ)..s, ∫ x : Coordinates 4, euclideanHeat4 v x) = s := by
    rw [intervalIntegral.integral_of_le hs.le]
    calc
      _ = ∫ _v in Set.Ioc (0 : ℝ) s, (1 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
        exact euclideanHeat4_integral hv.1
      _ = _ := by simp [Real.volume_Ioc, hs.le]
  rw [hmass, euclideanHeat4_origin]
  field_simp [hs.ne', Real.pi_ne_zero]
  ring

theorem euclideanHeat4_scale {t : ℝ} (ht : 0 < t) (x : Coordinates 4) :
    euclideanHeat4 t x = ((4 * Real.pi * t) ^ 2)⁻¹ *
      gaussianProfile (1 / 4) ((Real.sqrt t)⁻¹ • x) := by
  have hr : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  unfold euclideanHeat4
  rw [gaussianProfile, squareSum_smul, inv_pow, Real.sq_sqrt ht.le]
  congr 2
  field_simp [ht.ne']

/-- Periodized heat kernel written as a nonnegative lattice sum, so its
convergence follows from the uniform bound below. -/
def periodHeat4 (L t : ℝ) (x : Coordinates 4) : ℝ≥0∞ :=
  periodize L (fun y => ENNReal.ofReal (euclideanHeat4 t y)) x

theorem euclideanHeat4_measurable (t : ℝ) : Measurable (euclideanHeat4 t) := by
  unfold euclideanHeat4 squareSum
  fun_prop

theorem periodHeat4_measurable (L t : ℝ) : Measurable (periodHeat4 L t) :=
  periodize_measurable L ((euclideanHeat4_measurable t).ennreal_ofReal)

theorem periodHeat4_add_period (L t : ℝ) (x : Coordinates 4) (k : Grid 4) :
    periodHeat4 L t (x + gridPoint L k) = periodHeat4 L t x :=
  periodize_add_gridPoint L _ x k

theorem periodHeat4_mass {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    (∫⁻ x in periodCell L, periodHeat4 L t x) = 1 := by
  unfold periodHeat4
  rw [lintegral_periodize hL (euclideanHeat4_measurable t).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (euclideanHeat4_integrable ht)
      (Filter.Eventually.of_forall (euclideanHeat4_nonneg t)), euclideanHeat4_integral ht,
    ENNReal.ofReal_one]

private theorem euclideanHeat4_sup (t : ℝ) (ht : 0 < t) (u : Coordinates 4) :
    euclideanHeat4 t u ≤ ((4 * Real.pi * t) ^ 2)⁻¹ := by
  unfold euclideanHeat4
  have hexp : Real.exp (-squareSum u / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (squareSum_nonneg u)) (by positivity)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (sq_nonneg _))

private theorem euclideanHeat4_semigroup_lintegral {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : Coordinates 4) :
    (∫⁻ y : Coordinates 4, ENNReal.ofReal (euclideanHeat4 s (x - y)) *
      ENNReal.ofReal (euclideanHeat4 t y)) = ENNReal.ofReal (euclideanHeat4 (s + t) x) := by
  have hI : Integrable (fun y => euclideanHeat4 s (x - y) * euclideanHeat4 t y) := by
    apply ((euclideanHeat4_integrable ht).const_mul (((4 * Real.pi * s) ^ 2)⁻¹)).mono'
    · exact ((euclideanHeat4_measurable s).comp (measurable_const.sub measurable_id) |>.mul
        (euclideanHeat4_measurable t)).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (euclideanHeat4_nonneg _ _) (euclideanHeat4_nonneg _ _))]
      exact mul_le_mul_of_nonneg_right (euclideanHeat4_sup s hs _) (euclideanHeat4_nonneg _ _)
  simp_rw [← ENNReal.ofReal_mul (euclideanHeat4_nonneg s _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall
    (fun y => mul_nonneg (euclideanHeat4_nonneg s (x - y)) (euclideanHeat4_nonneg t y))),
    euclideanHeat4_semigroup hs ht]

/-- Heat-semigroup composition on one fundamental cell. Unfolding one
periodization converts the torus integral into Euclidean Gaussian convolutions. -/
theorem periodHeat4_semigroup {L s t : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (x z : Coordinates 4) :
    (∫⁻ y in periodCell L, periodHeat4 L s (x - y) * periodHeat4 L t (y - z)) =
      periodHeat4 L (s + t) (x - z) := by
  let F : Coordinates 4 → ℝ≥0∞ := fun y =>
    periodHeat4 L s (x - y) * ENNReal.ofReal (euclideanHeat4 t (y - z))
  have hF : Measurable F := ((periodHeat4_measurable L s).comp
    (measurable_const.sub measurable_id)).mul (((euclideanHeat4_measurable t).comp
      (measurable_id.sub_const z)).ennreal_ofReal)
  have hperiod (y : Coordinates 4) (k : Grid 4) :
      periodHeat4 L s (x - (y + gridPoint L k)) = periodHeat4 L s (x - y) := by
    have h := periodHeat4_add_period L s (x - (y + gridPoint L k)) k
    rw [show x - (y + gridPoint L k) + gridPoint L k = x - y by abel] at h
    exact h.symm
  calc
    _ = ∫⁻ y in periodCell L, periodize L F y := by
      apply lintegral_congr
      intro y
      unfold periodize
      simp_rw [F, hperiod]
      simp_rw [show ∀ k : Grid 4, y + gridPoint L k - z = (y - z) + gridPoint L k from fun _ => by abel]
      exact ENNReal.tsum_mul_left.symm
    _ = ∫⁻ y, F y := lintegral_periodize hL hF
    _ = ∫⁻ y : Coordinates 4, ∑' k : Grid 4, ENNReal.ofReal
        (euclideanHeat4 s ((x + gridPoint L k) - y)) * ENNReal.ofReal (euclideanHeat4 t (y - z)) := by
      apply lintegral_congr
      intro y
      unfold F periodHeat4 periodize
      rw [← ENNReal.tsum_mul_right]
      congr 1
      funext k
      rw [show x - y + gridPoint L k = (x + gridPoint L k) - y by abel]
    _ = _ := by
      have hmf (k : Grid 4) : AEMeasurable (fun y : Coordinates 4 => ENNReal.ofReal
          (euclideanHeat4 s ((x + gridPoint L k) - y)) * ENNReal.ofReal (euclideanHeat4 t (y - z))) volume :=
        (((euclideanHeat4_measurable s).comp (measurable_const.sub measurable_id)).ennreal_ofReal.mul
          ((euclideanHeat4_measurable t).comp (measurable_id.sub_const z)).ennreal_ofReal).aemeasurable
      rw [lintegral_tsum hmf]
      apply tsum_congr
      intro k
      rw [← lintegral_add_right_eq_self (μ := volume) _ z]
      simp only [add_sub_cancel_right]
      simp_rw [show ∀ y : Coordinates 4,
        (x + gridPoint L k) - (y + z) = ((x - z) + gridPoint L k) - y from fun _ => by abel]
      exact euclideanHeat4_semigroup_lintegral hs ht _

/-- The zeroth derivative case of the paper's `uvl:heat-sup`. This bound
holds at every lifted point and all positive times, including the long tail. -/
theorem periodHeat4_uniform : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {L t : ℝ},
    0 < L → 0 < t → ∀ x : Coordinates 4,
      periodHeat4 L t x ≤ C * ENNReal.ofReal (t⁻¹ ^ 2 + L⁻¹ ^ 4) := by
  obtain ⟨B, hB, hbound⟩ := gaussianProfile_lattice_bound (a := 1 / 4) (by norm_num)
  let c : ℝ := ((4 * Real.pi) ^ 2)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨ENNReal.ofReal c * B, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB, ?_⟩
  intro L t hL ht x
  let mesh := L / Real.sqrt t
  let u := -((Real.sqrt t)⁻¹ • x)
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hm : 0 < mesh := div_pos hL hs
  have hscale (k : Grid 4) : (Real.sqrt t)⁻¹ • (x + gridPoint L k) = gridPoint mesh k - u := by
    funext j
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, gridPoint,
      mesh, u, div_eq_mul_inv]
    ring
  have hr : ((4 * Real.pi * t) ^ 2)⁻¹ = c * t⁻¹ ^ 2 := by
    unfold c
    rw [mul_pow, mul_inv, inv_pow]
  have hexact : t⁻¹ ^ 2 * (1 + mesh⁻¹ ^ 4) = t⁻¹ ^ 2 + L⁻¹ ^ 4 := by
    have hs4 : (Real.sqrt t) ^ 4 = t ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt ht.le]
    rw [show mesh⁻¹ = Real.sqrt t / L from inv_div L (Real.sqrt t), div_pow, hs4]
    field_simp [ht.ne', hL.ne']
  unfold periodHeat4 periodize
  simp_rw [euclideanHeat4_scale ht, hscale, hr, ENNReal.ofReal_mul (by positivity : 0 ≤ c * t⁻¹ ^ 2)]
  rw [ENNReal.tsum_mul_left]
  calc
    _ ≤ ENNReal.ofReal (c * t⁻¹ ^ 2) * (B * (1 + ENNReal.ofReal (mesh⁻¹ ^ 4))) :=
      mul_le_mul_left' (hbound mesh hm u) _
    _ = _ := by
      rw [← hexact, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (by positivity : 0 ≤ t⁻¹ ^ 2),
        ENNReal.ofReal_add zero_le_one (by positivity : 0 ≤ mesh⁻¹ ^ 4), ENNReal.ofReal_one]
      ac_rfl

private theorem squareSum_gridPoint_one_ge_one (k : Grid 4) (hk : k ≠ 0) :
    1 ≤ squareSum (gridPoint 1 k) := by
  have hx : ∃ j, k j ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨j, hj⟩ := hx
  have hInt : (1 : ℤ) ≤ (k j) ^ 2 := by
    have hpos : (0 : ℤ) < (k j) ^ 2 := sq_pos_of_ne_zero hj
    omega
  have hReal : (1 : ℝ) ≤ ((k j : ℤ) : ℝ) ^ 2 := by exact_mod_cast hInt
  refine hReal.trans ?_
  unfold squareSum
  simp only [gridPoint, one_mul]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (((k i : ℤ) : ℝ))) (Finset.mem_univ j)

/-- All nonzero periodic images at the origin are exponentially small at
short heat times. The excluded integer vector is the Euclidean heat term. -/
theorem periodHeat4_nonzero_images : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {L t : ℝ},
    1 ≤ L → 0 < t → t ≤ 1 →
      ENNReal.ofReal (t ^ 2) *
        (∑' k : {k : Grid 4 // k ≠ 0}, ENNReal.ofReal (euclideanHeat4 t (gridPoint L k.1))) ≤
      C * ENNReal.ofReal (Real.exp (-L ^ 2 / (8 * t))) := by
  obtain ⟨B, hB, hb⟩ := gaussianProfile_lattice_bound (a := 1 / 8) (by norm_num)
  let c : ℝ := ((4 * Real.pi) ^ 2)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨ENNReal.ofReal c * (B * 2), ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hB (by simp)), ?_⟩
  intro L t hL ht ht₁
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hL₂ : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hratio : 1 ≤ L ^ 2 / t := (one_le_div ht).2 (ht₁.trans hL₂)
  have hscale (k : Grid 4) : (Real.sqrt t)⁻¹ • gridPoint L k =
      (L / Real.sqrt t) • gridPoint 1 k := by
    funext j
    simp [gridPoint, div_eq_mul_inv]
    ring
  have hterm (k : {k : Grid 4 // k ≠ 0}) : euclideanHeat4 t (gridPoint L k.1) ≤
      (c * t⁻¹ ^ 2) * (Real.exp (-L ^ 2 / (8 * t)) * gaussianProfile (1 / 8) (gridPoint 1 k.1)) := by
    rw [euclideanHeat4_scale ht, hscale, show ((4 * Real.pi * t) ^ 2)⁻¹ = c * t⁻¹ ^ 2 by
      unfold c; rw [mul_pow, mul_inv, inv_pow]]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [gaussianProfile, gaussianProfile, squareSum_smul, div_pow, Real.sq_sqrt ht.le, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk := squareSum_gridPoint_one_ge_one k.1 k.2
    have hprod := mul_nonneg (sub_nonneg.mpr hratio) (sub_nonneg.mpr hk)
    have hexp : -L ^ 2 / (8 * t) = -(L ^ 2 / t) / 8 := by ring
    rw [hexp]
    nlinarith only [hprod, hratio, hk]
  have hsum : (∑' k : {k : Grid 4 // k ≠ 0}, ENNReal.ofReal (gaussianProfile (1 / 8) (gridPoint 1 k.1))) ≤
      B * 2 := by
    have hfull := hb 1 zero_lt_one (0 : Coordinates 4)
    simp only [sub_zero, inv_one, one_pow, ENNReal.ofReal_one, one_add_one_eq_two] at hfull
    exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun k : Grid 4 => ENNReal.ofReal (gaussianProfile (1 / 8) (gridPoint 1 k)))).trans hfull
  calc
    _ ≤ ENNReal.ofReal (t ^ 2) * (∑' k : {k : Grid 4 // k ≠ 0},
        ENNReal.ofReal ((c * t⁻¹ ^ 2) * (Real.exp (-L ^ 2 / (8 * t)) *
          gaussianProfile (1 / 8) (gridPoint 1 k.1)))) :=
      mul_le_mul_left' (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hterm k)) _
    _ = ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-L ^ 2 / (8 * t))) *
        (∑' k : {k : Grid 4 // k ≠ 0}, ENNReal.ofReal (gaussianProfile (1 / 8) (gridPoint 1 k.1))) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c * t⁻¹ ^ 2),
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.tsum_mul_left]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ 2)]
      rw [show t ^ 2 * (c * t⁻¹ ^ 2) = c by
        rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, mul_one]]
      rw [mul_assoc]
    _ ≤ _ := by
      have h := mul_le_mul_left' hsum (ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-L ^ 2 / (8 * t))))
      exact h.trans_eq (by ac_rfl)

/-- Positive complex-time heat kernel used on the angled resolvent path. -/
def complexHeat4 (z : ℂ) (x : Coordinates 4) : ℂ :=
  (((4 * Real.pi : ℝ) : ℂ) * z)⁻¹ ^ 2 *
    Complex.exp ((-(squareSum x / 4) : ℝ) * z⁻¹)

theorem complexHeat4_ofReal (t : ℝ) (x : Coordinates 4) :
    complexHeat4 t x = (euclideanHeat4 t x : ℂ) := by
  unfold complexHeat4 euclideanHeat4
  push_cast
  rw [inv_pow]
  congr 2
  ring

/-- The zeroth complex Gaussian kernel bound from `uvl:complex-heat`.
It uses the actual sector geometry `Re z / |z|² ≥ κ / |z|`. -/
theorem complexHeat4_sector_bound {z : ℂ} {κ : ℝ} (hκ : 0 < κ)
    (hz : z ≠ 0) (hsector : κ * ‖z‖ ≤ z.re) (x : Coordinates 4) :
    ‖complexHeat4 z x‖ ≤ κ⁻¹ ^ 2 * euclideanHeat4 (‖z‖ / κ) x := by
  have hnorm := norm_pos_iff.mpr hz
  have hpos : 0 < ‖z‖ / κ := div_pos hnorm hκ
  have hreal : κ / ‖z‖ ≤ (z⁻¹).re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq, le_div_iff₀ (sq_pos_of_pos hnorm)]
    convert hsector using 1
    field_simp [hnorm.ne']
    ring
  have hExp : -(squareSum x / 4) * (z⁻¹).re ≤ -squareSum x / (4 * (‖z‖ / κ)) := by
    have hnonpos : -(squareSum x / 4) ≤ 0 := neg_nonpos.mpr
      (div_nonneg (squareSum_nonneg x) (by norm_num))
    have h := mul_le_mul_of_nonpos_left hreal hnonpos
    convert h using 1
    field_simp [hnorm.ne', hκ.ne']
  have hscalar : ((4 * Real.pi * ‖z‖)⁻¹) ^ 2 = κ⁻¹ ^ 2 * ((4 * Real.pi * (‖z‖ / κ)) ^ 2)⁻¹ := by
    field_simp [hnorm.ne', hκ.ne', Real.pi_ne_zero]
  unfold complexHeat4 euclideanHeat4
  rw [norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hscalar, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
    (by positivity)) (by positivity)

end

end PAM4D
