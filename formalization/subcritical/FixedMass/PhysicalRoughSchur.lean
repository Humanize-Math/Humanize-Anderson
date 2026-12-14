import FixedMass.PhysicalRoughEvent
import FixedMass.ScreeningWeightedSchur
import FixedMass.ScreeningRareSupport

/-! On the actual terminal covering event the heat-smoothed effective
operator has the small norm used to remove screening, v9, §9.3. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalRoughKernelMajorant (r z : ℝ) (x : UnitTorus) : ℝ :=
  (z / r ^ 6) / (1 + dist x 0 / r) ^ 16

set_option maxHeartbeats 850000 in
theorem exists_integral_physicalRoughKernelMajorant_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {r z : ℝ}, 0 < r → 0 ≤ z →
      (∫ x, physicalRoughKernelMajorant r z x) ≤ C * r⁻¹ ^ 2 * z := by
  obtain ⟨A,hA,hMoment⟩ := exists_torusSecondMoment_le_of_power_bounds
  refine ⟨16 + A, by positivity, ?_⟩
  intro r z hr hz
  let F := physicalRoughKernelMajorant r z
  let μ : Measure UnitTorus := volume
  let E := Metric.closedBall (0 : UnitTorus) r
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  have hDen (x : UnitTorus) : 1 ≤ 1 + dist x 0 / r := le_add_of_nonneg_right (div_nonneg dist_nonneg hr.le)
  have hPos (x : UnitTorus) : 0 < 1 + dist x 0 / r := zero_lt_one.trans_le (hDen x)
  have hC : Continuous F := continuous_const.div
    ((continuous_const.add ((continuous_id.dist continuous_const).div_const r)).pow 16)
    (fun x ↦ pow_ne_zero 16 (hPos x).ne')
  have hF (x : UnitTorus) : 0 ≤ F x := by dsimp [F, physicalRoughKernelMajorant]; positivity
  have hFi : Integrable F μ := hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBounds (x : UnitTorus) : F x ≤ z / r ^ 6 ∧ dist x 0 ^ 8 * F x ≤ z * r ^ 2 := by
    have hDenPow : 1 ≤ (1 + dist x 0 / r) ^ 16 := one_le_pow₀ (hDen x)
    refine ⟨div_le_self (by positivity) hDenPow, ?_⟩
    have hD₈ : (dist x 0 / r) ^ 8 ≤ (1 + dist x 0 / r) ^ 16 := by
      refine (pow_le_pow_left₀ (div_nonneg dist_nonneg hr.le)
        (le_add_of_nonneg_left zero_le_one) 8).trans ?_
      exact pow_le_pow_right₀ (hDen x) (by decide)
    have h₈ : dist x 0 ^ 8 ≤ r ^ 8 * (1 + dist x 0 / r) ^ 16 := by
      rw [div_pow] at hD₈
      simpa only [mul_comm] using (div_le_iff₀ (pow_pos hr _)).mp hD₈
    change dist x 0 ^ 8 * ((z / r ^ 6) / (1 + dist x 0 / r) ^ 16) ≤ _
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos (hPos _) _)).mpr
    refine (mul_le_mul_of_nonneg_right h₈ (by positivity)).trans_eq ?_
    field_simp [hr.ne']
    ring
  have hNear : (∫ x in E, F x ∂μ) ≤ 16 * r⁻¹ ^ 2 * z := by
    have h := integral_mono (hFi.integrableOn : Integrable F (μ.restrict E))
      (integrable_const (z / r ^ 6)) (fun x ↦ (hBounds x).1)
    rw [setIntegral_const, smul_eq_mul] at h
    have hVol := ENNReal.toReal_mono ENNReal.ofReal_ne_top (unitTorus_volume_closedBall_le 0 hr.le)
    rw [ENNReal.toReal_ofReal (by positivity)] at hVol
    apply h.trans ((mul_le_mul_of_nonneg_right hVol (by positivity)).trans_eq ?_)
    field_simp [hr.ne']
    ring
  let G (x : UnitTorus) := F x * dist x 0 ^ 2
  have hGc : Continuous G := hC.mul ((continuous_id.dist continuous_const).pow 2)
  have hGi : Integrable G μ := hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGn (x : UnitTorus) : 0 ≤ G x := mul_nonneg (hF x) (sq_nonneg _)
  have hFar : (∫ x in Eᶜ, F x ∂μ) ≤ A * r⁻¹ ^ 2 * z := by
    calc
      _ ≤ ∫ x in Eᶜ, r⁻¹ ^ 2 * G x ∂μ := by
        refine integral_mono_ae hFi.integrableOn (hGi.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem (μ := μ) hE.compl] with x hx
        have hdist : r ≤ dist x 0 := le_of_lt (by simpa only [E, mem_compl_iff, Metric.mem_closedBall,
          not_le] using hx)
        have hSq : 1 ≤ r⁻¹ ^ 2 * dist x 0 ^ 2 := by
          rw [← mul_pow]
          exact one_le_pow₀ (by rw [← div_eq_inv_mul]; exact (one_le_div hr).mpr hdist)
        have hh := mul_le_mul_of_nonneg_left hSq (hF x)
        dsimp only [G]
        nlinarith only [hh]
      _ ≤ r⁻¹ ^ 2 * ∫ x, G x ∂μ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hGi (Eventually.of_forall hGn)) (sq_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hMoment hz hr F hC hF hBounds) (sq_nonneg _)).trans_eq (by ring)
  change (∫ x, F x ∂μ) ≤ _
  rw [← integral_add_compl hE hFi]
  exact (add_le_add hNear hFar).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem exists_norm_heat_smoothed_le_of_roughEnvelope : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {t r z : ℝ} (ht : 0 < t), 0 < r → 0 ≤ z → ∀ V : UnitTorusOperator,
      (∀ x y, physicalRoughKernelEnvelope ht r V x y ≤ z) →
      ‖torusFourierHeat t ht.le * V * torusFourierHeat t ht.le‖ ≤ C * r⁻¹ ^ 2 * z := by
  obtain ⟨C,hC,hMajor⟩ := exists_integral_physicalRoughKernelMajorant_le
  refine ⟨C,hC,?_⟩
  intro t r z ht hr hz V hEnv
  let F := physicalRoughKernelMajorant r z
  let G := physicalHeatSmoothedKernel ht V
  let H : UnitTorusOperator := torusFourierHeat (L := 1) t ht.le
  let B := z / r ^ 6
  have hB : 0 ≤ B := by positivity
  have hFM : Continuous F := continuous_const.div
    ((continuous_const.add ((continuous_id.dist continuous_const).div_const r)).pow 16)
    (fun x ↦ pow_ne_zero 16 (by positivity : 0 < 1 + dist x 0 / r).ne')
  have hGM : Continuous G := continuous_physicalHeatSmoothedKernel ht V
  have hBound (x y : UnitTorus) : ‖G (x,y)‖ ≤ F (x - y) := by
    change ‖G (x,y)‖ ≤ B / (1 + dist (x - y) 0 / r) ^ 16
    rw [dist_zero_right, ← dist_eq_norm]
    apply (le_div_iff₀ (by positivity : 0 < (1 + dist x y / r) ^ 16)).mpr
    have h := hEnv x y
    change r ^ 6 * (1 + dist x y / r) ^ 16 * ‖G (x,y)‖ ≤ z at h
    apply (le_div_iff₀ (pow_pos hr 6)).mpr
    convert h using 1
    ring
  have hBnd (p : UnitTorus × UnitTorus) : ‖G p‖ ≤ B := by
    refine (hBound p.1 p.2).trans ?_
    exact div_le_self hB (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg hr.le)))
  let A : UnitTorusOperator := boundedIntegralKernelOperator hGM.measurable hB hBnd
  have hEq : H * V * H = A := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    exact (physicalHeatSmoothedKernel_is_integral_kernel ht V f).symm.trans
      (boundedIntegralKernelOperator_coe hGM.measurable hB hBnd f).symm
  have hEven (x y : UnitTorus) : F (x - y) = F (y - x) := by
    dsimp only [F, physicalRoughKernelMajorant]
    rw [dist_zero_right, dist_zero_right, ← dist_eq_norm, ← dist_eq_norm, dist_comm x y]
  have hShift (a : UnitTorus) : (∫ y : UnitTorus, F (y - a)) = ∫ y : UnitTorus, F y := by
    let T : UnitTorus ≃ᵐ UnitTorus := MeasurableEquiv.addRight (-a)
    have hT : MeasurePreserving T (volume : Measure UnitTorus) volume :=
      measurePreserving_add_right volume (-a)
    have h := hT.integral_comp' F
    change (∫ y : UnitTorus, F (y + -a)) = ∫ y : UnitTorus, F y at h
    simpa only [sub_eq_add_neg] using h
  rw [hEq]
  refine norm_boundedIntegralKernelOperator_le_of_schur hGM.measurable hB hBnd (by positivity) ?_ ?_
  · intro x
    calc
      _ ≤ ∫ y, F (y - x) := integral_mono
        ((hGM.comp (continuous_const.prodMk continuous_id)).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hFM.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (fun y ↦ (hBound x y).trans_eq (hEven x y))
      _ = ∫ y, F y := hShift x
      _ ≤ _ := hMajor hr hz
  · intro y
    calc
      _ ≤ ∫ x, F (x - y) := integral_mono
        ((hGM.comp (continuous_id.prodMk continuous_const)).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hFM.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (fun x ↦ hBound x y)
      _ = ∫ x, F x := hShift y
      _ ≤ _ := hMajor hr hz

end FixedMass
