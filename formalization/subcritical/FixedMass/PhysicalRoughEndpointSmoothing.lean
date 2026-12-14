import FixedMass.PhysicalRoughWeight
import FixedMass.PhysicalCutoffKernelTransfer
import FixedMass.PhysicalRoughJoint

/-! Weighted estimates for extra heat smoothing on the first endpoint
of a physical effective kernel. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem uvScaledRelativeWeight_antitone_radius {r R : ℝ} (hr : 0 < r) (hRr : r ≤ R)
    (p : ℕ) (u : UnitTorus) : uvScaledRelativeWeight R p u ≤ uvScaledRelativeWeight r p u := by
  unfold uvScaledRelativeWeight
  have hR : 0 < R := hr.trans_le hRr
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg dist_nonneg hR.le))
    (add_le_add_left (div_le_div_of_nonneg_left dist_nonneg hr hRr) 1) p

theorem weighted_physicalHeatKernel_le_rough_at_first_endpoint {t r R : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hRr : r ≤ R) (V : UnitTorusOperator) (x y : UnitTorus) :
    uvScaledRelativeWeight R 16 (x-y) * ‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤
      r⁻¹^6 * physicalRoughKernelSupremum ht r V x := by
  have hLocal := (physicalRoughKernelSupremum_le_iff ht hr V x).1 le_rfl x
    (Metric.mem_closedBall_self (by positivity)) y
  have hScale : r^6 * (uvScaledRelativeWeight r 16 (x-y) * ‖physicalHeatSmoothedKernel ht V (x,y)‖) =
      physicalRoughKernelEnvelope ht r V x y := by
    unfold physicalRoughKernelEnvelope uvScaledRelativeWeight
    rw [show dist (x-y) 0 = dist x y by simp only [dist_eq_norm,sub_zero]]
    ring
  refine (mul_le_mul_of_nonneg_right (uvScaledRelativeWeight_antitone_radius hr hRr 16 (x-y))
    (norm_nonneg _)).trans ?_
  have h := mul_le_mul_of_nonneg_left hLocal (show 0 ≤ r⁻¹^6 by positivity)
  rwa [← hScale,← mul_assoc,← mul_pow, inv_mul_cancel₀ hr.ne',one_pow,one_mul] at h

def physicalRoughSmoothedEnvelope {t : ℝ} (ht : 0 < t) (r R s : ℝ)
    (V : UnitTorusOperator) (x : UnitTorus) : ℝ :=
  ∫ z, (uvScaledRelativeWeight R 16 (x-z) * compactTorusHeat4 1 s (x-z)) *
    physicalRoughKernelSupremum ht r V z

set_option maxHeartbeats 850000 in
private theorem measurable_rough_static_center {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (V : UnitTorusOperator) : Measurable (physicalRoughKernelSupremum ht r V) := by
  let F : Unit → UnitTorusOperator := fun _ ↦ V
  have hF : Measurable (fun q : Unit × (UnitTorus × UnitTorus) ↦ physicalHeatSmoothedKernel ht (F q.1) q.2) := by
    change Measurable (physicalHeatSmoothedKernel ht V ∘ (Prod.snd : Unit × (UnitTorus × UnitTorus) → _))
    exact (continuous_physicalHeatSmoothedKernel ht V).measurable.comp measurable_snd
  have hPair : Measurable (fun z : UnitTorus ↦ ((),z)) := measurable_const.prodMk measurable_id
  change Measurable ((fun q : Unit × UnitTorus ↦ physicalRoughKernelSupremum ht r (F q.1) q.2) ∘
    (fun z ↦ ((),z)))
  exact (measurable_physicalRoughKernelSupremum_joint ht hr F hF).comp hPair

set_option maxHeartbeats 850000 in
theorem weighted_physicalMixedHeatKernel_le_smoothedEnvelope {s t r R : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hRr : r ≤ R)
    (V : UnitTorusOperator) (x y : UnitTorus) :
    uvScaledRelativeWeight R 16 (x-y) *
      ‖⟪physicalHeatVector (add_pos hs ht) x,V (physicalHeatVector ht y)⟫_ℂ‖ ≤
      r⁻¹^6 * physicalRoughSmoothedEnvelope ht r R s V x := by
  let w := uvScaledRelativeWeight R 16 (L := 1)
  let X := physicalRoughKernelSupremum ht r V
  let H (z : UnitTorus) := compactTorusHeat4 1 s (x-z)
  let F (z : UnitTorus) := torusHeatKernel 1 s (x,z) * physicalHeatSmoothedKernel ht V (z,y)
  let G (z : UnitTorus) := r⁻¹^6 * (w (x-z) * H z * X z)
  have hR : 0 < R := hr.trans_le hRr
  have hw (z : UnitTorus) : 0 ≤ w z := zero_le_one.trans (uvScaledRelativeWeight_one_le hR 16 z)
  have hH (z : UnitTorus) : 0 ≤ H z := periodHeat4Real_nonneg _ _ _
  have hX (z : UnitTorus) : 0 ≤ X z := physicalRoughKernelSupremum_nonneg ht hr V z
  have hwH : Continuous (fun z : UnitTorus ↦ w (x-z) * H z) :=
    ((uvScaledRelativeWeight_continuous R 16 1).comp (continuous_const.sub continuous_id)).mul
    ((uvCompactTorusHeat4_continuous hs).comp (continuous_const.sub continuous_id))
  have hF : Continuous F := ((physicalHeatKernelContinuous s hs).continuous.comp
    (continuous_const.prodMk continuous_id)).mul ((continuous_physicalHeatSmoothedKernel ht V).comp
      (continuous_id.prodMk continuous_const))
  have hFI : Integrable F := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨A,hA⟩ := (isCompact_range hwH).bddAbove
  obtain ⟨B,hB⟩ := (isCompact_range (continuous_physicalRoughKernelEnvelope ht r V)).bddAbove
  have hGX : Integrable G := by
    have hG : Measurable G := measurable_const.mul (hwH.measurable.mul (measurable_rough_static_center ht hr V))
    refine (integrable_const (r⁻¹^6*A*B)).mono' hG.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have hB' : X z ≤ B := (physicalRoughKernelSupremum_le_iff ht hr V z).2 fun a _ b ↦ hB ⟨(a,b),rfl⟩
    have hGz : 0 ≤ G z := mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (hw _) (hH _)) (hX _))
    rw [Real.norm_of_nonneg hGz]
    calc
      _ ≤ r⁻¹^6 * (A*B) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hA ⟨z,rfl⟩) hB' (hX z) ((mul_nonneg (hw _) (hH _)).trans (hA ⟨z,rfl⟩))) (by positivity)
      _ = _ := by ring
  have hPoint (z : UnitTorus) : w (x-y) * ‖F z‖ ≤ G z := by
    have hW : w (x-y) ≤ w (x-z)*w (z-y) := by
      rw [show x-y = (x-z)+(z-y) by abel]
      exact uvScaledRelativeWeight_add_le hR 16 _ _
    have hRough := weighted_physicalHeatKernel_le_rough_at_first_endpoint ht hr hRr V z y
    change w (x-y) * ‖(H z : ℂ) * physicalHeatSmoothedKernel ht V (z,y)‖ ≤ G z
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hH z)]
    calc
      _ ≤ (w (x-z)*w (z-y)) * (H z * ‖physicalHeatSmoothedKernel ht V (z,y)‖) :=
        mul_le_mul_of_nonneg_right hW (mul_nonneg (hH z) (norm_nonneg _))
      _ = (w (x-z)*H z) * (w (z-y) * ‖physicalHeatSmoothedKernel ht V (z,y)‖) := by ring
      _ ≤ G z := (mul_le_mul_of_nonneg_left hRough (mul_nonneg (hw _) (hH z))).trans_eq (by dsimp only [G]; ring)
  rw [physicalMixedHeatKernel_resmooth_left hs ht V x y]
  change w (x-y) * ‖∫ z, F z‖ ≤ r⁻¹^6 * physicalRoughSmoothedEnvelope ht r R s V x
  calc
    _ ≤ w (x-y) * (∫ z, ‖F z‖) := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F) (hw _)
    _ = ∫ z, w (x-y)*‖F z‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ z, G z := integral_mono (hFI.norm.const_mul _) hGX hPoint
    _ = _ := by rw [integral_const_mul]; rfl

private theorem physicalHeatSmoothedKernel_resmooth_right {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (V : UnitTorusOperator) (x y : UnitTorus) :
    physicalHeatSmoothedKernel (add_pos hs ht) V (x,y) =
      ∫ z, torusHeatKernel 1 s (y,z) *
        ⟪physicalHeatVector (add_pos hs ht) x,V (physicalHeatVector ht z)⟫_ℂ := by
  let A (z : UnitTorus) := torusHeatKernel 1 s (y,z) • physicalHeatVector ht z
  let f := physicalHeatVector (add_pos hs ht) x
  have hA : Continuous A := ((physicalHeatKernelContinuous s hs).continuous.comp
    (continuous_const.prodMk continuous_id)).smul (continuous_physicalHeatVector ht)
  have hAi : Integrable A := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ⟪f,V (physicalHeatVector (add_pos hs ht) y)⟫_ℂ = _
  rw [← physicalHeatVector_integral_smul hs ht y, ← V.integral_comp_comm hAi,
    ← integral_inner (𝕜 := ℂ) (V.integrable_comp hAi)]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by simp only [A,f,map_smul,inner_smul_right,smul_eq_mul]

set_option maxHeartbeats 850000 in
theorem weighted_physicalHeatSmoothedKernel_le_smoothedEnvelope {s t r R : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hRr : r ≤ R)
    (V : UnitTorusOperator) (x y : UnitTorus) :
    uvScaledRelativeWeight R 16 (x-y) * ‖physicalHeatSmoothedKernel (add_pos hs ht) V (x,y)‖ ≤
      (∫ z, uvScaledRelativeWeight R 16 (L := 1) z * compactTorusHeat4 1 s z) *
        (r⁻¹^6 * physicalRoughSmoothedEnvelope ht r R s V x) := by
  let w := uvScaledRelativeWeight R 16 (L := 1)
  let H (z : UnitTorus) := compactTorusHeat4 1 s (y-z)
  let G (z : UnitTorus) := ⟪physicalHeatVector (add_pos hs ht) x,V (physicalHeatVector ht z)⟫_ℂ
  let M := r⁻¹^6 * physicalRoughSmoothedEnvelope ht r R s V x
  have hR : 0 < R := hr.trans_le hRr
  have hw (z : UnitTorus) : 0 ≤ w z := zero_le_one.trans (uvScaledRelativeWeight_one_le hR 16 z)
  have hH (z : UnitTorus) : 0 ≤ H z := periodHeat4Real_nonneg _ _ _
  have hC : Continuous (fun z : UnitTorus ↦ (H z : ℂ) * G z) :=
    (Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous hs).comp (continuous_const.sub continuous_id))).mul
    (continuous_const.inner (V.continuous.comp (continuous_physicalHeatVector ht)))
  have hI : Integrable (fun z : UnitTorus ↦ (H z : ℂ) * G z) := hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWeight : Continuous (fun z : UnitTorus ↦ w (z-y)*H z) :=
    ((uvScaledRelativeWeight_continuous R 16 1).comp (continuous_id.sub continuous_const)).mul
    ((uvCompactTorusHeat4_continuous hs).comp (continuous_const.sub continuous_id))
  have hIW : Integrable (fun z : UnitTorus ↦ w (z-y)*H z) :=
    hWeight.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPoint (z : UnitTorus) : w (x-y) * ‖(H z : ℂ)*G z‖ ≤ (w (z-y)*H z)*M := by
    have hW : w (x-y) ≤ w (x-z)*w (z-y) := by
      rw [show x-y = (x-z)+(z-y) by abel]
      exact uvScaledRelativeWeight_add_le hR 16 _ _
    have hLeft := weighted_physicalMixedHeatKernel_le_smoothedEnvelope hs ht hr hRr V x z
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hH z)]
    calc
      _ ≤ (w (x-z)*w (z-y)) * (H z*‖G z‖) := mul_le_mul_of_nonneg_right hW (mul_nonneg (hH z) (norm_nonneg _))
      _ = (w (z-y)*H z)*(w (x-z)*‖G z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLeft (mul_nonneg (hw _) (hH z))
  rw [physicalHeatSmoothedKernel_resmooth_right hs ht V x y]
  change w (x-y) * ‖∫ z, (H z : ℂ)*G z‖ ≤ _
  calc
    _ ≤ w (x-y) * (∫ z, ‖(H z : ℂ)*G z‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hw _)
    _ = ∫ z, w (x-y)*‖(H z : ℂ)*G z‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ z, (w (z-y)*H z)*M := integral_mono (hI.norm.const_mul _) (hIW.mul_const M) hPoint
    _ = _ := by
      rw [integral_mul_const]
      have hShift : (∫ z, w (z-y)*H z) = ∫ z, w z*compactTorusHeat4 1 s z := by
        calc
          _ = ∫ z, w (z-y)*compactTorusHeat4 1 s (z-y) := by
            apply integral_congr_ae
            exact .of_forall fun z ↦ by
              change w (z-y)*H z = w (z-y)*compactTorusHeat4 1 s (z-y)
              rw [show H z = compactTorusHeat4 1 s (-(z-y)) by dsimp only [H]; congr 1; abel,
                compactTorusHeat4_even]
          _ = _ := integral_sub_right_eq_self (fun z ↦ w z*compactTorusHeat4 1 s z) y
      rw [hShift]

end FixedMass
