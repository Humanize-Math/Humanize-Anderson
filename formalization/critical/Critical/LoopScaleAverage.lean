import Critical.LoopScaleError

/-! The signed kernel error is integrated only after the second
difference and the mass subtraction have both been made. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

variable (m : UnitTorusMollifier)
def spatialBill (m : UnitTorusMollifier) := (∫ x, |velocity m x|) * spatialCost m

theorem bill_nonneg : 0 ≤ spatialBill m :=
  mul_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (spatial_nonneg m)

theorem signed_error (hL : 0 < L) (hx : m.radius ≤ L/2) (hT : 1 ≤ T) (hu : T ≤ L^2)
    (ht : t ∈ Icc T⁻¹ T) (hd : Short d) :
    |(∫ x, velocity m x * spatialDiff L t d x) - mainVelocity m d t| ≤
      spatialBill m * T^2/L^2 := by
  let F (x : X) := velocity m x * spatialDiff L t d x
  let G (x : X) := velocity m x * spatialMain t d x
  let D := spatialCost m * T^2/L^2
  have hh (x : X) : ‖F x-G x‖ ≤ |velocity m x| * D := by
    rw [Real.norm_eq_abs]
    by_cases h : m.radius < ‖x‖
    · simp [F,G,velocity_support m x h]
    unfold F G
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (spatial_error m hL hx hT hu ht hd (not_lt.mp h))
      (abs_nonneg _)
  have hc := (velocity_smooth m).continuous
  have hi : Integrable (fun x => |velocity m x| * D) :=
    (hc.integrable_of_hasCompactSupport (velocity_compact m)).abs.mul_const _
  have hm : Measurable F := by
    have hc' := (tone_cont L d).measurable
    have hp := periodHeat4Real_measurable L t
    unfold F spatialDiff massive period
    fun_prop
  have hg : Integrable G := (hc.mul (main_cont _ _)).integrable_of_hasCompactSupport
    (velocity_compact _).mul_right
  have he : Integrable (fun x => F x-G x) :=
    hi.mono' (hm.aestronglyMeasurable.sub hg.1) (.of_forall hh)
  have hf : Integrable F := (he.add hg).congr (.of_forall fun x => sub_add_cancel _ _)
  change |(∫ x, F x) - ∫ x, G x| ≤ _
  rw [← Real.norm_eq_abs,← integral_sub hf hg]
  exact (norm_integral_le_of_norm_le hi (.of_forall hh)).trans_eq (by
    rw [integral_mul_const,spatialBill];unfold D;ring)

theorem main_meas (d : I) : Measurable (mainVelocity m d) := by
  have hc := (velocity_smooth m).continuous
  have he := phase_cont d
  have hh : Measurable (fun z : ℝ × X => velocity m z.2 * spatialMain z.1 d z.2) := by
    unfold spatialMain euclidean squareSum
    fun_prop
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem average_error (hL : 0 < L) (hx : (pair m).radius ≤ L/2)
    (hT : 1 ≤ T) (hu : T ≤ L^2) (hd : Short d)
    (hi : Summable (fun k => |change m L⁻¹ k|)) :
    |(∫ t in T⁻¹..T, instant m L d t) -
      (primitive (pair m) d T - primitive (pair m) d T⁻¹)| ≤
        (spatialBill (pair m)*T^2/L^2)*T := by
  have hp := zero_lt_one.trans_le hT
  have hl := inv_pos.mpr hp
  have h₀ : T⁻¹ ≤ T := (inv_le_one_of_one_le₀ hT).trans hT
  let D := spatialBill (pair m)*T^2/L^2
  have h (t : ℝ) (ht : t ∈ Icc T⁻¹ T) :
      ‖instant m L d t-mainVelocity (pair m) d t‖ ≤ D := by
    rw [Real.norm_eq_abs,physical_wave m hL (hl.trans_le ht.1) d hi]
    exact signed_error _ hL hx hT hu ht hd
  have hf : IntervalIntegrable (instant m L d) volume T⁻¹ T := by
    refine (instant_interval m hp hd hi).1.mono_set ?_
    rw [uIcc_of_le h₀,uIcc_of_le hp.le]
    exact Icc_subset_Icc hl.le le_rfl
  have hg : IntervalIntegrable (mainVelocity (pair m) d) volume T⁻¹ T := by
    have hh : IntervalIntegrable (fun t => D+|instant m L d t|) volume T⁻¹ T :=
      intervalIntegrable_const.add hf.abs
    refine hh.mono_fun' (main_meas _ _).aestronglyMeasurable ?_
    rw [uIoc_of_le h₀]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have he := norm_sub_le (instant m L d t) (instant m L d t-mainVelocity (pair m) d t)
    rw [sub_sub_cancel,Real.norm_eq_abs (instant m L d t)] at he
    exact he.trans ((add_le_add le_rfl (h t ⟨ht.1.le,ht.2⟩)).trans_eq (add_comm _ _))
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => derivative (pair m) (hl.trans_le ((uIcc_of_le h₀ ▸ ht : t ∈ Icc T⁻¹ T).1)) d) hg
  rw [← hs,← intervalIntegral.integral_sub hf hg,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D) ?_).trans ?_
  · rw [uIoc_of_le h₀]
    exact fun t ht => h t ⟨ht.1.le,ht.2⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
  have he := bill_nonneg (pair m)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hl.le) (by unfold D;positivity)

end Critical.TwoLoop.Return.Difference
