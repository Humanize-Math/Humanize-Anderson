import Critical.AlarmCrude
import FixedMass.PhysicalCumulantNear

/-! Second moments of the normalized heat slots. A quantitative version
of removal of a small exceptional set is used twice, for the near bound
and for the approximation by regional readings. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V : Z → UnitTorusOperator} {t r B K γ : ℝ} {ht : 0 < t}

omit [IsProbabilityMeasure μ] in
private theorem of_integral {X : Z → ℂ}
    (hI : Integrable (fun z => ‖X z‖ ^ 2) μ) {a : ℝ} (ha : 0 ≤ a)
    (h : (∫ z, ‖X z‖ ^ 2 ∂μ) ≤ a ^ 2) : eLpNorm X 2 μ ≤ ENNReal.ofReal a := by
  rw [show (2:ℝ≥0∞) = ↑(2:ℕ) by norm_num]
  rw [eLpNorm_eq_lintegral_rpow_enorm (Nat.cast_ne_zero.mpr (by decide)) (ENNReal.natCast_ne_top _),
    ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_pow ha, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num : (↑(2:ℕ):ℝ) ≠ 0), ENNReal.rpow_one]

theorem off_small {X : Z → ℂ} (hm : Measurable X) {E : Set Z} {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hE : μ E ≤ ENNReal.ofReal (d^2))
    (hgood : ∀ᵐ z ∂μ, z ∉ E → ‖X z‖ ≤ a) (hbound : ∀ᵐ z ∂μ, ‖X z‖ ≤ b) :
    eLpNorm X 2 μ ≤ ENNReal.ofReal (a + b*d) := by
  let S := toMeasurable μ E
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hμ : μ.real S ≤ d^2 := by
    unfold Measure.real S
    rw [measure_toMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE).trans_eq
      (ENNReal.toReal_ofReal (sq_nonneg _))
  have hi : Integrable (fun z => ‖X z‖^2) μ := by
    apply Integrable.mono' (integrable_const (b^2)) (hm.norm.pow_const _).aestronglyMeasurable
    filter_upwards [hbound] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hj : Integrable (S.indicator (fun _ => b^2)) μ := (integrable_const _).indicator hs
  have hle : ∀ᵐ z ∂μ, ‖X z‖^2 ≤ a^2 + S.indicator (fun _ => b^2) z := by
    filter_upwards [hgood,hbound] with z hz hw
    by_cases h : z ∈ S
    · rw [Set.indicator_of_mem h]
      exact (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [Set.indicator_of_not_mem h,add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (hz (fun hi => h (subset_toMeasurable μ E hi))) _
  apply of_integral hi (by positivity)
  refine (integral_mono_ae hi ((integrable_const _).add hj) hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hj,integral_const,
    show μ.real Set.univ = 1 by rw [Measure.real, measure_univ, ENNReal.toReal_one],one_smul,
    integral_indicator hs, setIntegral_const,smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right hμ (sq_nonneg b),mul_nonneg ha (mul_nonneg hb hd)]

theorem rough_of_rare {a : ℝ} (k : Kernel μ V ht) (ha : 0 ≤ a) (hb : 0 < B)
    (h : ∀ x y, μ {z | a < ‖slot ht r V x y z‖} ≤ ENNReal.ofReal ((a/B)^2))
    (hu : ∀ x y, ∀ᵐ z ∂μ, ‖slot ht r V x y z‖ ≤ B) :
    Rough μ V ht r (2*a) := by
  intro x y
  have he := off_small (slot_measurable k r x y) ha hb.le (div_nonneg ha hb.le) (h x y)
    (.of_forall fun _ hz => le_of_not_gt hz) (hu x y)
  rwa [mul_div_cancel₀ _ hb.ne', ← two_mul] at he


omit [IsProbabilityMeasure μ] in
theorem rough_of_supremum {a : ℝ} (k : Kernel μ V ht) (ha : 0 ≤ a) (hr : 0 < r)
    (hi : ∀ x, Integrable (fun z => physicalRoughKernelSupremum ht r (V z) x ^ 2) μ)
    (h : ∀ x, (∫ z, physicalRoughKernelSupremum ht r (V z) x ^ 2 ∂μ) ≤ a^2) :
    Rough μ V ht r a := by
  intro x y
  have he (z) : ‖slot ht r V x y z‖ ≤ physicalRoughKernelSupremum ht r (V z) x := by
    have hh := (physicalRoughKernelSupremum_le_iff ht hr (V z) x).mp le_rfl x
      (Metric.mem_closedBall_self (by positivity)) y
    have hd : 1 ≤ (1 + dist x y / r) ^ 16 := one_le_pow₀ (le_add_of_nonneg_right
      (div_nonneg dist_nonneg hr.le))
    rw [slot,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg hr.le _) hd)
      (norm_nonneg _)).trans hh
  have hle (z) := pow_le_pow_left₀ (norm_nonneg _) (he z) 2
  have hx : Integrable (fun z => ‖slot ht r V x y z‖^2) μ := by
    apply Integrable.mono' (hi x) ((slot_measurable k r x y).norm.pow_const _).aestronglyMeasurable
    exact .of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle z
  exact of_integral hx ha ((integral_mono hx (hi x) hle).trans (h x))

end Critical.Shield.Alarm

