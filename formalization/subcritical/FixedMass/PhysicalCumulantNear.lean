import FixedMass.PhysicalRoughGapMoments
import FixedMass.CumulantIndependentSplit

/-! Fixed-order near bounds for the actual ordinary and marked kernels,
obtained from the local rough moments and the screened gap. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators ENNReal FixedMass
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem eLpNorm_natCast_le_of_norm_pow_integral {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {Y : Ω → E} {k : ℕ} (hk : 0 < k)
    (hI : Integrable (fun ω ↦ ‖Y ω‖ ^ k) P) {b : ℝ} (hb : 0 ≤ b)
    (hBound : (∫ ω, ‖Y ω‖ ^ k ∂P) ≤ b ^ k) : eLpNorm Y k P ≤ ENNReal.ofReal b := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [eLpNorm_eq_lintegral_rpow_enorm (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k),
    ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ ENNReal.ofReal (b ^ k) ^ (1 / (k : ℝ)) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hBound) (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_pow hb, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        mul_one_div_cancel hkR.ne', ENNReal.rpow_one]

theorem physicalHeatSmoothedKernel_eLpNorm_le_of_rough_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {t r B : ℝ} (ht : 0 < t) (hr : 0 < r) (hB : 0 ≤ B)
    (V : Ω → UnitTorusOperator) (x y : UnitTorus) {k : ℕ} (hk : 0 < k)
    (hI : Integrable (fun ω ↦ physicalRoughKernelSupremum ht r (V ω) x ^ k) P)
    (hMom : (∫ ω, physicalRoughKernelSupremum ht r (V ω) x ^ k ∂P) ≤ B ^ k) :
    eLpNorm (fun ω ↦ physicalHeatSmoothedKernel ht (V ω) (x,y)) k P ≤ ENNReal.ofReal (r⁻¹ ^ 6 * B) := by
  let R (ω : Ω) := physicalRoughKernelSupremum ht r (V ω) x
  let a := r⁻¹ ^ 6
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hR (ω : Ω) : 0 ≤ R ω := physicalRoughKernelSupremum_nonneg ht hr (V ω) x
  have hKer (ω : Ω) : ‖physicalHeatSmoothedKernel ht (V ω) (x,y)‖ ≤ a * R ω := by
    have hEnv := (physicalRoughKernelSupremum_le_iff ht hr (V ω) x).mp le_rfl x
      (Metric.mem_closedBall_self (by positivity)) y
    have hd : 1 ≤ (1 + dist x y / r) ^ 16 := one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg hr.le))
    have hSize : r ^ 6 * ‖physicalHeatSmoothedKernel ht (V ω) (x,y)‖ ≤ R ω :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg hr.le _) hd) (norm_nonneg _)).trans hEnv
    calc
      _ = a * (r ^ 6 * ‖physicalHeatSmoothedKernel ht (V ω) (x,y)‖) := by
        rw [← mul_assoc, show a * r ^ 6 = 1 by dsimp only [a]; rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow], one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSize ha
  have hPow (ω : Ω) : ‖a * R ω‖ ^ k = a ^ k * R ω ^ k := by
    rw [Real.norm_of_nonneg (mul_nonneg ha (hR ω)),mul_pow]
  refine (eLpNorm_mono_ae_real (.of_forall hKer)).trans
    (eLpNorm_natCast_le_of_norm_pow_integral hk ?_ (mul_nonneg ha hB) ?_)
  · simpa only [hPow] using hI.const_mul (a ^ k)
  · simp only [hPow,integral_const_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left hMom (pow_nonneg ha _)

set_option maxHeartbeats 850000 in
theorem norm_physicalScreenedCumulant_le_of_rough_moments {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r α D B : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hα : 0 < α) (hD : 0 ≤ D) (hB : 0 ≤ B) (hCard : 0 < Fintype.card I)
    (U : ScreeningPotentialSection Ω) (marked : I → Bool) (x : I × Bool → UnitTorus) :
    let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let V (ω : Ω) := effectivePotential K (U.operator ω)
    let J (ω : Ω) := effectiveMarked K (U.operator ω)
    (∀ a : UnitTorus, Integrable (fun ω ↦ physicalRoughKernelSupremum ht r (V ω) a ^ Fintype.card I) P) →
    (∀ a : UnitTorus, (∫ ω, physicalRoughKernelSupremum ht r (V ω) a ^ Fintype.card I ∂P) ≤ B ^ Fintype.card I) →
    (∀ᵐ ω ∂P, ∀ a b, ‖physicalHeatSmoothedKernel ht (J ω) (a,b)‖ ≤ D * r⁻¹ ^ 4) →
    ‖physicalHeatCumulant P ht (fun i ↦ if marked i then J else V) x‖ ≤
      cumulantWeightSum I * ∏ i, if marked i then D * r⁻¹ ^ 4 else r⁻¹ ^ 6 * B := by
  intro K ht V J hInt hMom hJ
  let Y (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht ((if marked i then J else V) ω)
    (x (i,false),x (i,true))
  let A (i : I) := if marked i then D * r⁻¹ ^ 4 else r⁻¹ ^ 6 * B
  have hVf := measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le
    U.operator_measurable m (r ^ 2) hm (pow_pos hr 2)
  have hJf := measurable_effectiveMarked_total_apply U.operator U.bound_nonneg U.operator_norm_le
    U.operator_measurable m (r ^ 2) hm (pow_pos hr 2)
  have hY (i : I) : Measurable (Y i) := by
    have hApply (f : UnitTorusL2) : Measurable (fun ω ↦ (if marked i then J else V) ω f) := by
      cases h : marked i
      · simpa only [h,Bool.false_eq_true,if_false] using hVf f
      · simpa only [h,if_true] using hJf f
    change Measurable (fun ω ↦ innerSL ℂ (physicalHeatVector ht (x (i,false)))
      ((if marked i then J else V) ω (physicalHeatVector ht (x (i,true)))))
    exact (innerSL ℂ (physicalHeatVector ht (x (i,false)))).measurable.comp
      (hApply (physicalHeatVector ht (x (i,true))))
  have hA (i : I) : 0 ≤ A i := by
    unfold A
    split <;> positivity
  change ‖uvOrderedCumulant P Y‖ ≤ cumulantWeightSum I * ∏ i, A i
  apply norm_uvOrderedCumulant_le_of_slotLpBounds Y hY A hA
  intro i
  cases h : marked i
  · simpa only [Y,A,h,Bool.false_eq_true,if_false] using
      physicalHeatSmoothedKernel_eLpNorm_le_of_rough_moment P ht hr hB V (x (i,false)) (x (i,true)) hCard
        (hInt _) (hMom _)
  · have hLp := eLpNorm_le_of_ae_bound (p := (Fintype.card I : ℝ≥0∞))
      (hJ.mono fun ω hω ↦ hω (x (i,false)) (x (i,true)))
    simpa only [Y,A,h,if_true,measure_univ,ENNReal.one_rpow,one_mul] using hLp

end FixedMass
