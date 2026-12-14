import PAM4D.Heat
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped ENNReal Interval

noncomputable section

namespace PAM4D

theorem periodHeat4_finite {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (x : Coordinates 4) :
    periodHeat4 L t x < ∞ := by
  obtain ⟨C, hC, hbound⟩ := periodHeat4_uniform
  exact (hbound hL ht x).trans_lt (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)

def periodMeasure4 (L : ℝ) : Measure (Coordinates 4) := volume.restrict (periodCell L)

theorem periodMeasure4_finite {L : ℝ} (hL : 0 < L) : IsFiniteMeasure (periodMeasure4 L) := by
  constructor
  rw [periodMeasure4, Measure.restrict_apply_univ, periodCell_volume hL]
  exact ENNReal.ofReal_lt_top

def periodHeat4Real (L t : ℝ) (x : Coordinates 4) : ℝ := (periodHeat4 L t x).toReal

theorem periodHeat4Real_measurable (L t : ℝ) : Measurable (periodHeat4Real L t) :=
  (periodHeat4_measurable L t).ennreal_toReal

theorem periodHeat4Real_nonneg (L t : ℝ) (x : Coordinates 4) : 0 ≤ periodHeat4Real L t x :=
  ENNReal.toReal_nonneg

theorem euclideanHeat4_dilation {ε : ℝ} (hε : 0 < ε) (t : ℝ) (x : Coordinates 4) :
    euclideanHeat4 (ε ^ 2 * t) (ε • x) = ε⁻¹ ^ 4 * euclideanHeat4 t x := by
  by_cases ht : t = 0
  · simp [ht, euclideanHeat4]
  unfold euclideanHeat4
  rw [squareSum_smul]
  have hArg : -(ε ^ 2 * squareSum x) / (4 * (ε ^ 2 * t)) = -squareSum x / (4 * t) := by
    field_simp [hε.ne', ht]
    ring
  have hScale : ((4 * Real.pi * (ε ^ 2 * t)) ^ 2)⁻¹ = ε⁻¹ ^ 4 * ((4 * Real.pi * t) ^ 2)⁻¹ := by
    field_simp [hε.ne', ht, Real.pi_ne_zero]
    ring
  rw [hArg, hScale, mul_assoc]

/-- Heat time and volume rescaling used at the ultraviolet entry.
No density factors are absorbed into the change of physical period. -/
theorem periodHeat4Real_dilation {L ε : ℝ} (hε : 0 < ε) (t : ℝ) (z : Coordinates 4) :
    periodHeat4Real L (ε ^ 2 * t) (ε • z) = ε⁻¹ ^ 4 * periodHeat4Real (L / ε) t z := by
  have hx (k : Grid 4) : ε • z + gridPoint L k = ε • (z + gridPoint (L / ε) k) := by
    funext j
    change ε * z j + L * (k j : ℝ) = ε * (z j + L / ε * (k j : ℝ))
    field_simp [hε.ne']
    ring
  unfold periodHeat4Real periodHeat4 periodize
  simp_rw [hx, euclideanHeat4_dilation hε, ENNReal.ofReal_mul (by positivity : 0 ≤ ε⁻¹ ^ 4)]
  rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε⁻¹ ^ 4)]

theorem periodHeat4Real_uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ {L t : ℝ},
    0 < L → 0 < t → ∀ x : Coordinates 4,
      periodHeat4Real L t x ≤ C * (t⁻¹ ^ 2 + L⁻¹ ^ 4) := by
  obtain ⟨C, hC, hbound⟩ := periodHeat4_uniform
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro L t hL ht x
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top).ne
    (hbound hL ht x)
  simpa only [periodHeat4Real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
    0 ≤ t⁻¹ ^ 2 + L⁻¹ ^ 4)] using h

theorem periodHeat4Real_mass {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    (∫ x, periodHeat4Real L t x ∂periodMeasure4 L) = 1 := by
  unfold periodHeat4Real periodMeasure4
  rw [integral_toReal (periodHeat4_measurable L t).aemeasurable
    (Filter.Eventually.of_forall (periodHeat4_finite hL ht)), periodHeat4_mass hL ht,
    ENNReal.toReal_one]

theorem periodHeat4_neg (L t : ℝ) (x : Coordinates 4) : periodHeat4 L t (-x) = periodHeat4 L t x := by
  unfold periodHeat4 periodize
  rw [← (Equiv.neg (Grid 4)).tsum_eq (f := fun k : Grid 4 =>
    ENNReal.ofReal (euclideanHeat4 t (-x + gridPoint L k)))]
  apply tsum_congr
  intro k
  change ENNReal.ofReal (euclideanHeat4 t (-x + gridPoint L (-k))) = _
  have hk : gridPoint L (-k) = -(gridPoint L k) := by
    funext j
    simp [gridPoint]
  rw [hk, show -x + -gridPoint L k = -(x + gridPoint L k) by abel]
  have hsq (y : Coordinates 4) : squareSum (-y) = squareSum y := by
    simp only [squareSum, Pi.neg_apply, neg_sq]
  unfold euclideanHeat4
  rw [hsq]

theorem periodHeat4Real_semigroup {L s t : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (x z : Coordinates 4) :
    (∫ y, periodHeat4Real L s (x - y) * periodHeat4Real L t (y - z) ∂periodMeasure4 L) =
      periodHeat4Real L (s + t) (x - z) := by
  have hm : Measurable (fun y => periodHeat4 L s (x - y) * periodHeat4 L t (y - z)) :=
    ((periodHeat4_measurable L s).comp (measurable_const.sub measurable_id)).mul
      ((periodHeat4_measurable L t).comp (measurable_id.sub_const _))
  have hf : ∀ᵐ y ∂periodMeasure4 L, periodHeat4 L s (x - y) * periodHeat4 L t (y - z) < ∞ :=
    Filter.Eventually.of_forall fun y => ENNReal.mul_lt_top (periodHeat4_finite hL hs _) (periodHeat4_finite hL ht _)
  simp_rw [periodHeat4Real, ← ENNReal.toReal_mul]
  rw [integral_toReal hm.aemeasurable hf, periodMeasure4, periodHeat4_semigroup hL hs ht x z]

/-- Positive-time torus heat kernel as a bilinear complex-valued kernel. -/
def torusHeat4 (L t : ℝ) (x y : Coordinates 4) : ℂ :=
  (periodHeat4Real L t (x - y) : ℂ)

theorem torusHeat4_symm (L t : ℝ) (x y : Coordinates 4) :
    torusHeat4 L t x y = torusHeat4 L t y x := by
  unfold torusHeat4 periodHeat4Real
  rw [← neg_sub x y, periodHeat4_neg]

theorem torusHeat4_semigroup {L s t : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (x z : Coordinates 4) :
    (∫ y, torusHeat4 L s x y * torusHeat4 L t y z ∂periodMeasure4 L) = torusHeat4 L (s + t) x z := by
  simp_rw [torusHeat4, ← Complex.ofReal_mul, integral_complex_ofReal, periodHeat4Real_semigroup hL hs ht]

/-- The exponentially small image correction in the real diagonal heat
kernel at short times (`uvl:heat-images`, zeroth derivative). -/
theorem periodHeat4Real_origin_error : ∃ C : ℝ, 0 ≤ C ∧ ∀ {L t : ℝ}, 1 ≤ L → 0 < t → t ≤ 1 →
    t ^ 2 * |periodHeat4Real L t 0 - euclideanHeat4 t 0| ≤ C * Real.exp (-L ^ 2 / (8 * t)) := by
  obtain ⟨C, hC, hbound⟩ := periodHeat4_nonzero_images
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro L t hL ht ht₁
  let remainder := ∑' k : {k : Grid 4 // k ≠ 0}, ENNReal.ofReal (euclideanHeat4 t (gridPoint L k.1))
  have hsplit : periodHeat4 L t 0 = ENNReal.ofReal (euclideanHeat4 t 0) + remainder := by
    unfold periodHeat4 periodize remainder
    simp only [zero_add]
    let f := fun k : Grid 4 => ENNReal.ofReal (euclideanHeat4 t (gridPoint L k))
    change (∑' k, f k) = ENNReal.ofReal (euclideanHeat4 t 0) + ∑' k : {k : Grid 4 // k ≠ 0}, f k.1
    have h := ENNReal.summable.tsum_add_tsum_compl (s := ({0} : Set (Grid 4))) (f := f) ENNReal.summable
    have hsingle : (∑' x : ({0} : Set (Grid 4)), f x.1) = f 0 := by
      rw [tsum_eq_single (⟨0, Set.mem_singleton _⟩ : ({0} : Set (Grid 4)))]
      intro k hk
      exact (hk (Subtype.ext k.2)).elim
    have hzero : f 0 = ENNReal.ofReal (euclideanHeat4 t 0) := by simp [f]
    rw [← h, hsingle, hzero]
    rfl
  have hfin := periodHeat4_finite (zero_lt_one.trans_le hL) ht (0 : Coordinates 4)
  have hrem : remainder ≠ ∞ := (lt_of_le_of_lt (by rw [hsplit]; exact le_add_self) hfin).ne
  have hreal : periodHeat4Real L t 0 - euclideanHeat4 t 0 = remainder.toReal := by
    unfold periodHeat4Real
    rw [hsplit, ENNReal.toReal_add ENNReal.ofReal_ne_top hrem, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _),
      add_sub_cancel_left]
  rw [hreal, abs_of_nonneg ENNReal.toReal_nonneg]
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top).ne (hbound hL ht ht₁)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t),
    ENNReal.toReal_ofReal (Real.exp_nonneg _), remainder] using h

def taggedHeatI (L s : ℝ) : ℝ :=
  2 * s * ∫ v in (0 : ℝ)..s, periodHeat4Real L (v + s) 0

def taggedHeatJ (L s : ℝ) : ℝ := 2 * s ^ 2 * periodHeat4Real L s 0

private theorem periodHeat4Real_time_measurable (L : ℝ) (x : Coordinates 4) :
    Measurable (fun t => periodHeat4Real L t x) := by
  refine (Measurable.ennreal_tsum (fun k : Grid 4 => ?_)).ennreal_toReal
  change Measurable (fun t => ENNReal.ofReal (euclideanHeat4 t (x + gridPoint L k)))
  unfold euclideanHeat4
  fun_prop

/-- Error in both diagonal loop integrals of the mixed scalar equation.
The heat-time radius is `s = r²`. Constants are independent of the period. -/
theorem taggedHeatIJ_error : ∃ C : ℝ, 0 ≤ C ∧ ∀ {L s : ℝ}, 1 ≤ L → 0 < s → s ≤ 1 / 2 →
    |taggedHeatI L s - (16 * Real.pi ^ 2)⁻¹| ≤ C * Real.exp (-L ^ 2 / (16 * s)) ∧
    |taggedHeatJ L s - (8 * Real.pi ^ 2)⁻¹| ≤ C * Real.exp (-L ^ 2 / (16 * s)) := by
  obtain ⟨C, hC, hc⟩ := periodHeat4Real_origin_error
  obtain ⟨B, hB, hb⟩ := periodHeat4Real_uniform
  refine ⟨2 * C, by positivity, ?_⟩
  intro L s hL hs hs₁
  let e := C * Real.exp (-L ^ 2 / (16 * s))
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hterm (v : ℝ) (hv0 : 0 ≤ v) (hvs : v ≤ s) :
      |periodHeat4Real L (v + s) 0 - euclideanHeat4 (v + s) 0| ≤ e / s ^ 2 := by
    have ht : 0 < v + s := add_pos_of_nonneg_of_pos hv0 hs
    have hsle : s ≤ v + s := by linarith
    have hs_sq : s ^ 2 ≤ (v + s) ^ 2 := pow_le_pow_left₀ hs.le hsle 2
    have htime : v + s ≤ 1 := by linarith
    have hExp : Real.exp (-L ^ 2 / (8 * (v + s))) ≤ Real.exp (-L ^ 2 / (16 * s)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) (by linarith))
    apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
    calc
      _ ≤ (v + s) ^ 2 * |periodHeat4Real L (v + s) 0 - euclideanHeat4 (v + s) 0| := by
        rw [mul_comm _ (s ^ 2)]
        exact mul_le_mul_of_nonneg_right hs_sq (abs_nonneg _)
      _ ≤ e := (hc hL ht htime).trans (mul_le_mul_of_nonneg_left hExp hC)
  have hper : IntervalIntegrable (fun v => periodHeat4Real L (v + s) 0) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
    apply (integrable_const (B * (s⁻¹ ^ 2 + L⁻¹ ^ 4))).mono'
    · exact ((periodHeat4Real_time_measurable L 0).comp (measurable_id.add_const s)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
      rw [Real.norm_of_nonneg (periodHeat4Real_nonneg _ _ _)]
      refine (hb hLpos (add_pos hv.1 hs) 0).trans (mul_le_mul_of_nonneg_left ?_ hB)
      apply add_le_add_right
      exact pow_le_pow_left₀ (inv_nonneg.mpr (add_pos hv.1 hs).le) (inv_anti₀ hs (le_add_of_nonneg_left hv.1.le)) 2
  have heu : IntervalIntegrable (fun v => euclideanHeat4 (v + s) 0) volume 0 s := by
    simp only [euclideanHeat4_origin]
    apply ContinuousOn.intervalIntegrable
    refine ((continuous_const.mul (continuous_id.add continuous_const)).pow 2).continuousOn.inv₀ ?_
    intro v hv
    rw [Set.uIcc_of_le hs.le] at hv
    exact pow_ne_zero _ (mul_pos (by positivity) (add_pos_of_nonneg_of_pos hv.1 hs)).ne'
  have hint : |∫ v in (0 : ℝ)..s, periodHeat4Real L (v + s) 0 - euclideanHeat4 (v + s) 0| ≤
      (e / s ^ 2) * s := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (C := e / s ^ 2)
      (f := fun v => periodHeat4Real L (v + s) 0 - euclideanHeat4 (v + s) 0)
      (fun v hv => by
        rw [Set.uIoc_of_le hs.le] at hv
        simpa only [Real.norm_eq_abs] using hterm v hv.1.le hv.2)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hs] using h
  have hI : |taggedHeatI L s - (16 * Real.pi ^ 2)⁻¹| ≤ 2 * e := by
    rw [taggedHeatI, ← euclideanHeat4_tagged_I hs, ← mul_sub, ← intervalIntegral.integral_sub hper heu,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
    refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
    field_simp [hs.ne']
    ring
  have hJ0 : 2 * s ^ 2 * euclideanHeat4 s 0 = (8 * Real.pi ^ 2)⁻¹ := by
    rw [euclideanHeat4_origin]
    field_simp [hs.ne', Real.pi_ne_zero]
    ring
  have hJ : |taggedHeatJ L s - (8 * Real.pi ^ 2)⁻¹| ≤ 2 * e := by
    rw [taggedHeatJ, ← hJ0, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s ^ 2), mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_comm (s ^ 2)]
    simpa only [zero_add] using (le_div_iff₀ (sq_pos_of_pos hs)).mp (hterm 0 le_rfl hs.le)
  exact ⟨by simpa only [e, ← mul_assoc] using hI, by simpa only [e, ← mul_assoc] using hJ⟩

end PAM4D
