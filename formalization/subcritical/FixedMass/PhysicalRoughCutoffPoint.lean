import FixedMass.PhysicalRoughEndpointSmoothing
import FixedMass.PhysicalRoughConnectorBound
import FixedMass.PhysicalHeatKernelSpatialDecay
import PAM4D.MixedDiagonalWeight

/-! A deterministic one-point roughness comparison through an interval
with a fixed physical screening potential. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalHeatVector_congr_cutoff_time {s t : ℝ} {hs : 0 < s} {ht : 0 < t}
    (h : s = t) (x : UnitTorus) : physicalHeatVector hs x = physicalHeatVector ht x := by
  subst t
  rfl

private theorem physicalHeatSmoothedKernel_congr_cutoff_time {s t : ℝ}
    {hs : 0 < s} {ht : 0 < t} (h : s = t) (V : UnitTorusOperator) (x y : UnitTorus) :
    physicalHeatSmoothedKernel hs V (x,y) = physicalHeatSmoothedKernel ht V (x,y) := by
  subst t
  rfl

private theorem integral_of_lintegral_bound {f : UnitTorus → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ x, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal B) : (∫ x, f x) ≤ B := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf₀) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB h

private theorem exists_relative_connector_integral_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {m r R α : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 →
      r ≤ R → R ≤ 2*r → 0 ≤ α → α ≤ 1/10 →
      (∫ z : UnitTorus, uvScaledRelativeWeight R 16 z * cutoffIncrementHeatKernel m (r^2) (R^2) α z) ≤
        B * (R^2-r^2) := by
  obtain ⟨B,hB,hMass⟩ := exists_cutoffIncrementHeatKernel_relative_weight 16
  obtain ⟨_,_,hPoint⟩ := exists_cutoffIncrementHeatKernel_bounds 16
  refine ⟨B,hB,?_⟩
  intro m r R α hm hr hr₁ hRr hR₂ hα hα₁
  have hb : r^2 ≤ R^2 := pow_le_pow_left₀ hr.le hRr 2
  have hb₂ : R^2 ≤ 4*r^2 := (pow_le_pow_left₀ (hr.le.trans hRr) hR₂ 2).trans_eq (by ring)
  have hR : 0 < R := hr.trans_le hRr
  have hK (z : UnitTorus) : 0 ≤ cutoffIncrementHeatKernel m (r^2) (R^2) α z :=
    ((hPoint hm hr hr₁ hα hα₁ hb hb₂).1 z).1
  refine integral_of_lintegral_bound
    ((uvScaledRelativeWeight_continuous R 16 1).measurable.mul (measurable_cutoffIncrementHeatKernel m (r^2) (R^2) α))
    (fun z ↦ mul_nonneg (zero_le_one.trans (uvScaledRelativeWeight_one_le hR 16 z)) (hK z))
    (mul_nonneg hB (sub_nonneg.mpr hb)) ?_
  exact (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (uvScaledRelativeWeight_antitone_radius hr hRr 16 z) (hK z))).trans
      (hMass hm hr hr₁ hα hα₁ hb hb₂)

private theorem exists_weighted_exponential_integral_le {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R : ℝ}, 0 < R → ∀ y : UnitTorus,
      (∫ v, uvScaledRelativeWeight R 16 (v-y) * Real.exp (-γ*(dist v y/R))) ≤ B*R^4 := by
  obtain ⟨B,hB,hMass⟩ := exists_unitHaar_lintegral_weight_exp_distance_le hγ 16
  refine ⟨B,hB,?_⟩
  intro R hR y
  let F (z : UnitTorus) := uvScaledRelativeWeight R 16 z * Real.exp (-γ*(dist z 0/R))
  have hF : Continuous F := (uvScaledRelativeWeight_continuous R 16 1).mul
    (Real.continuous_exp.comp (continuous_const.mul ((continuous_id.dist continuous_const).div_const R)))
  have hShift : (∫ v, uvScaledRelativeWeight R 16 (v-y) * Real.exp (-γ*(dist v y/R))) =
      ∫ z, F z := by
    calc
      _ = ∫ v, F (v-y) := by
        apply integral_congr_ae
        exact .of_forall fun v ↦ by
          dsimp only [F]
          rw [show dist (v-y) 0 = dist v y by simp only [dist_eq_norm,sub_zero]]
      _ = _ := integral_sub_right_eq_self F y
  rw [hShift]
  exact integral_of_lintegral_bound hF.measurable
    (fun z ↦ mul_nonneg (zero_le_one.trans (uvScaledRelativeWeight_one_le hR 16 z)) (Real.exp_nonneg _))
    (by positivity) (hMass hR)

theorem physicalRoughSmoothedEnvelope_nonneg {t r R s : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hR : 0 < R) (V : UnitTorusOperator) (x : UnitTorus) :
    0 ≤ physicalRoughSmoothedEnvelope ht r R s V x :=
  integral_nonneg fun z ↦ mul_nonneg
    (mul_nonneg (zero_le_one.trans (uvScaledRelativeWeight_one_le hR 16 (x-z))) (periodHeat4Real_nonneg _ _ _))
    (physicalRoughKernelSupremum_nonneg ht hr V z)

set_option maxHeartbeats 1300000 in
theorem exists_physicalRoughKernelEnvelope_le_of_cutoff_change {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1/10) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r R : ℝ},
      ∀ (hr : 0 < r) (hRr : r < R), R ≤ 2*r → R ≤ 1 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      physicalScreeningGapAt m hm (hr.trans hRr) δ (U.operator ω) →
      ∀ x y : UnitTorus,
      let ta := mul_pos hα (pow_pos hr 2)
      let tb := mul_pos hα (pow_pos (hr.trans hRr) 2)
      let V := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω)
      let W := effectivePotential (cutoffGreen m (R^2) hm (pow_pos (hr.trans hRr) 2)) (U.operator ω)
      physicalRoughKernelEnvelope tb R W x y ≤
        A * physicalRoughSmoothedEnvelope ta r R (α*(R^2-r^2)) V x := by
  obtain ⟨D,γ,hD,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  obtain ⟨B,hB,hConnector⟩ := exists_relative_connector_integral_le
  obtain ⟨E,hE,hExp⟩ := exists_weighted_exponential_integral_le hγ
  obtain ⟨J,hJ,hHeat⟩ := compactTorusHeat4_scaled_weighted 16
  obtain ⟨N,hN,hBound⟩ := exists_cutoffIncrementHeatKernel_bounds 16
  let A := 64*(J*2^16)+48*B*D*E
  refine ⟨A,by dsimp only [A]; positivity,?_⟩
  intro Ω _ r R hr hRr hR₂ hR₁ hπ hTime U ω hGapA hGapB x y ta tb V W
  have hR : 0 < R := hr.trans hRr
  have hr₁ : r ≤ 1 := hRr.le.trans hR₁
  have hb : r^2 < R^2 := pow_lt_pow_left₀ hRr hr.le (by decide)
  have hb₂ : R^2 ≤ 4*r^2 := (pow_le_pow_left₀ hR.le hR₂ 2).trans_eq (by ring)
  let s := α*(R^2-r^2)
  have hs : 0 < s := mul_pos hα (sub_pos.mpr hb)
  have hTimeEq : s + α*r^2 = α*R^2 := by dsimp only [s]; ring
  have hS : s ≤ R^2 := by
    dsimp only [s]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg r)) hα.le).trans
      (mul_le_of_le_one_left (sq_nonneg R) (by linarith only [hα₁]))
  let w := uvScaledRelativeWeight R 16 (L := 1)
  let M := physicalRoughSmoothedEnvelope ta r R s V x
  let F (u : UnitTorus) := ⟪physicalHeatVector tb x,V (physicalHeatVector ta u)⟫_ℂ
  let K (z : UnitTorus) : ℂ := cutoffIncrementHeatKernel m (r^2) (R^2) α z
  let G (v : UnitTorus) := physicalHeatSmoothedKernel tb W (v,y)
  have hw (z : UnitTorus) : 0 ≤ w z := zero_le_one.trans (uvScaledRelativeWeight_one_le hR 16 z)
  have hM : 0 ≤ M := physicalRoughSmoothedEnvelope_nonneg ta hr hR V x
  have hLeft (u : UnitTorus) : w (x-u)*‖F u‖ ≤ r⁻¹^6*M := by
    have h := weighted_physicalMixedHeatKernel_le_smoothedEnvelope hs ta hr hRr.le V x u
    rw [physicalHeatVector_congr_cutoff_time (ht := tb) hTimeEq x] at h
    exact h
  have hK₀ (z : UnitTorus) := (hBound hm.le hr hr₁ hα.le hα₁ hb.le hb₂).1 z
  have hKN (z : UnitTorus) : ‖K z‖ = cutoffIncrementHeatKernel m (r^2) (R^2) α z := by
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg (hK₀ z).1)
  have hKb (z : UnitTorus) : ‖K z‖ ≤ N*(R^2-r^2)*r⁻¹^4 := by
    rw [hKN]
    exact (hK₀ z).2
  have hGD (v : UnitTorus) : ‖G v‖ ≤ D*R⁻¹^6*Real.exp (-γ*(dist v y/R)) :=
    hDecay hR hR₁ hπ hTime U ω hGapB v y
  have hGb (v : UnitTorus) : ‖G v‖ ≤ D*R⁻¹^6 := (hGD v).trans
    (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
        (div_nonneg dist_nonneg hR.le))))
  have hFc : Continuous F := continuous_const.inner (V.continuous.comp (continuous_physicalHeatVector ta))
  have hGc : Continuous G := (continuous_physicalHeatSmoothedKernel tb W).comp
    (continuous_id.prodMk continuous_const)
  obtain ⟨T,hT⟩ := (isCompact_range hFc.norm).bddAbove
  have hTb (u : UnitTorus) : ‖F u‖ ≤ T := hT ⟨u,rfl⟩
  have hKm : Measurable K := Complex.continuous_ofReal.measurable.comp
    (measurable_cutoffIncrementHeatKernel m (r^2) (R^2) α)
  have hConnectorI : (∫ z, w z*‖K z‖) ≤ B*(R^2-r^2) := by
    simp_rw [hKN]
    exact hConnector hm.le hr hr₁ hRr.le hR₂ hα.le hα₁
  have hGI : (∫ v, w (v-y)*‖G v‖) ≤ D*R⁻¹^6*(E*R^4) := by
    have hW : Continuous (fun v : UnitTorus ↦ w (v-y)) :=
      (uvScaledRelativeWeight_continuous R 16 1).comp (continuous_id.sub continuous_const)
    have hDecayC : Continuous (fun v : UnitTorus ↦ Real.exp (-γ*(dist v y/R))) :=
      Real.continuous_exp.comp (continuous_const.mul ((continuous_id.dist continuous_const).div_const R))
    calc
      _ ≤ ∫ v, (D*R⁻¹^6)*(w (v-y)*Real.exp (-γ*(dist v y/R))) := by
        refine integral_mono ((hW.mul hGc.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((continuous_const.mul (hW.mul hDecayC)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
        intro v
        exact (mul_le_mul_of_nonneg_left (hGD v) (hw _)).trans_eq (by ring)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hExp hR y) (by positivity)
  have hUnitA := screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2)
    (show 0 < δ/r^2 by positivity) _ (U.operator_inner_symmetric ω) hGapA
  have hUnitB := screenedFactor_isUnit_of_positive_gap hm (pow_pos hR 2)
    (show 0 < δ/R^2 by positivity) _ (U.operator_inner_symmetric ω) hGapB
  have hDiff := physicalEffectiveKernel_sub_of_cutoff_change hm hr hr₁ hα hα₁ hb.le hb₂ (U.operator ω)
    hUnitA hUnitB x y
  change physicalHeatSmoothedKernel tb W (x,y)-physicalHeatSmoothedKernel tb V (x,y) =
    ∫ u, ∫ v, F u*K (u-v)*G v at hDiff
  have hCorrection := weighted_integral_twoKernelFactors_le hR (mul_nonneg (by positivity) hM)
    F K G hFc.measurable hKm hGc.measurable ((norm_nonneg _).trans (hTb 0))
    (mul_nonneg (mul_nonneg hN (sub_nonneg.mpr hb.le)) (by positivity))
    (by positivity) hTb hKb hGb x y hLeft
  rw [← hDiff] at hCorrection
  have hDifference : w (x-y)*‖physicalHeatSmoothedKernel tb W (x,y)-physicalHeatSmoothedKernel tb V (x,y)‖ ≤
      (r⁻¹^6*M)*(B*(R^2-r^2))*(D*R⁻¹^6*(E*R^4)) :=
    hCorrection.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hConnectorI (by positivity)) hGI
      (integral_nonneg fun v ↦ mul_nonneg (hw _) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (by positivity) hM) (mul_nonneg hB (sub_nonneg.mpr hb.le))))
  have hHeatB : (∫ z : UnitTorus, w z*compactTorusHeat4 1 s z) ≤ J*2^16 := by
    refine (hHeat hR hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 16) hJ)
    have hSqrt : Real.sqrt s ≤ R := (Real.sqrt_le_iff).2 ⟨hR.le,hS⟩
    have hRatio : Real.sqrt s / R ≤ 1 := (div_le_one hR).2 hSqrt
    linarith only [hRatio]
  have hOld := weighted_physicalHeatSmoothedKernel_le_smoothedEnvelope hs ta hr hRr.le V x y
  rw [physicalHeatSmoothedKernel_congr_cutoff_time (ht := tb) hTimeEq V x y] at hOld
  have hBoth : w (x-y)*‖physicalHeatSmoothedKernel tb W (x,y)‖ ≤
      (J*2^16)*(r⁻¹^6*M)+(r⁻¹^6*M)*(B*(R^2-r^2))*(D*R⁻¹^6*(E*R^4)) := by
    have hTriangle : ‖physicalHeatSmoothedKernel tb W (x,y)‖ ≤
        ‖physicalHeatSmoothedKernel tb V (x,y)‖ +
          ‖physicalHeatSmoothedKernel tb W (x,y)-physicalHeatSmoothedKernel tb V (x,y)‖ := by
      have h := norm_add_le (physicalHeatSmoothedKernel tb V (x,y))
        (physicalHeatSmoothedKernel tb W (x,y)-physicalHeatSmoothedKernel tb V (x,y))
      rwa [show physicalHeatSmoothedKernel tb V (x,y) +
        (physicalHeatSmoothedKernel tb W (x,y)-physicalHeatSmoothedKernel tb V (x,y)) =
          physicalHeatSmoothedKernel tb W (x,y) by abel] at h
    exact ((mul_le_mul_of_nonneg_left hTriangle (hw _)).trans_eq (mul_add _ _ _)).trans
      (add_le_add (hOld.trans (mul_le_mul_of_nonneg_right hHeatB (by positivity))) hDifference)
  have hR₄ : R^4 ≤ 16*r^4 := (pow_le_pow_left₀ hR.le hR₂ 4).trans_eq (by ring)
  have hR₆ : R^6 ≤ 64*r^6 := (pow_le_pow_left₀ hR.le hR₂ 6).trans_eq (by ring)
  have hStep : R^2-r^2 ≤ 3*r^2 := by linarith only [hb₂]
  have hInv₁ : R^6*r⁻¹^6 ≤ 64 := calc
    _ ≤ (64*r^6)*r⁻¹^6 := mul_le_mul_of_nonneg_right hR₆ (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, mul_one]
  have hInv₂ : (R^2-r^2)*R^4*r⁻¹^6 ≤ 48 := calc
    _ ≤ (3*r^2)*(16*r^4)*r⁻¹^6 := mul_le_mul_of_nonneg_right
      (mul_le_mul hStep hR₄ (pow_nonneg hR.le _) (by positivity)) (by positivity)
    _ = 48*(r^6*r⁻¹^6) := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, mul_one]
  calc
    _ = R^6*(w (x-y)*‖physicalHeatSmoothedKernel tb W (x,y)‖) := by
      unfold physicalRoughKernelEnvelope w uvScaledRelativeWeight
      rw [show dist (x-y) 0 = dist x y by simp only [dist_eq_norm,sub_zero]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBoth (by positivity)
    _ = ((R^6*r⁻¹^6)*(J*2^16)+(R^2-r^2)*R^4*r⁻¹^6*(B*D*E))*M := by
      have hCancel : R^6*R⁻¹^6 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
      linear_combination (r⁻¹^6*M*B*(R^2-r^2)*D*E*R^4)*hCancel
    _ ≤ (64*(J*2^16)+48*(B*D*E))*M := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hInv₁ (by positivity)) (mul_le_mul_of_nonneg_right hInv₂ (by positivity))) hM
    _ = _ := by dsimp only [A,M,s]; ring

end FixedMass
