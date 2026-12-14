import FixedMass.PhysicalCutoffIncrementOperator
import FixedMass.PhysicalKernelSmoothing

/-! An exact spatial kernel identity across a scale interval with fixed
screening multiplier. This puts the random rough factor at the earlier
scale and the deterministic kernel bound at the later scale. -/

open Filter MeasureTheory PAM4D
open scoped ComplexConjugate FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalHeatInner_integral_apply {t : ℝ} (ht : 0 < t)
    (V : UnitTorusOperator) (f g : UnitTorusL2) :
    (∫ y, ⟪f, V (physicalHeatVector ht y)⟫_ℂ * g y) =
      ⟪f, V (torusFourierHeat t ht.le g)⟫_ℂ := by
  let S : UnitTorusOperator := torusFourierHeat t ht.le
  let h := V.adjoint f
  calc
    _ = ⟪S h, g⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [physicalHeat_apply_eventuallyEq_inner ht h] with y hy
      change ⟪f, V (physicalHeatVector ht y)⟫_ℂ * g y = ⟪S h y, g y⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_left, hy, RCLike.inner_apply]
      change ⟪h,physicalHeatVector ht y⟫_ℂ * g y = g y * (starRingEnd ℂ) ⟪physicalHeatVector ht y,h⟫_ℂ
      rw [inner_conj_symm,mul_comm]
    _ = _ := by
      rw [torusFourierHeat_inner_symmetric, ContinuousLinearMap.adjoint_inner_left]

set_option maxHeartbeats 850000 in
theorem physicalEffectiveKernel_sub_of_cutoff_change
    {m r b α : ℝ} (hm : 0 < m) (hr : 0 < r) (hr₁ : r ≤ 1) (hα : 0 < α) (hα₁ : α ≤ 1/10)
    (hb : r^2 ≤ b) (hb₁ : b ≤ 4*r^2) (U : UnitTorusOperator)
    (hA : IsUnit (1 - U * cutoffGreen m (r^2) hm (pow_pos hr 2)))
    (hB : IsUnit (1 - U * cutoffGreen m b hm ((pow_pos hr 2).trans_le hb))) (x y : UnitTorus) :
    let ta := mul_pos hα (pow_pos hr 2)
    let tb := mul_pos hα ((pow_pos hr 2).trans_le hb)
    let V := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) U
    let W := effectivePotential (cutoffGreen m b hm ((pow_pos hr 2).trans_le hb)) U
    physicalHeatSmoothedKernel tb W (x,y) - physicalHeatSmoothedKernel tb V (x,y) =
      ∫ u, ∫ v, ⟪physicalHeatVector tb x, V (physicalHeatVector ta u)⟫_ℂ *
        (cutoffIncrementHeatKernel m (r^2) b α (u-v) : ℂ) * physicalHeatSmoothedKernel tb W (v,y) := by
  intro ta tb V W
  let a := r^2
  have ha : 0 < a := sq_pos_of_pos hr
  have hb₀ : 0 < b := ha.trans_le hb
  have hShift : α*(a+b) < a := by
    have hb' : b ≤ 4*a := hb₁
    have h₀ : α*(a+b) ≤ α*(5*a) := mul_le_mul_of_nonneg_left (by linarith only [hb']) hα.le
    have h₁ := mul_le_mul_of_nonneg_right hα₁ (show 0 ≤ 5*a by positivity)
    linarith only [h₀,h₁,ha]
  let S : UnitTorusOperator := torusFourierHeat (α*a) ta.le
  let T : UnitTorusOperator := torusFourierHeat (α*b) tb.le
  let H := cutoffResidualIncrement m a b α hm
  have hFactor : cutoffGreen m b hm hb₀ - cutoffGreen m a hm ha = S * H * T := by
    simpa only [terminalSmoothing_eq_torusFourierHeat,H,S,T] using
      cutoffGreen_sub_factor_residual hm ha hb hα.le hShift
  have hDiff : W-V = V*(S*H*T)*W := by
    rw [← hFactor]
    exact effectivePotential_sub_of_cutoff_change hA hB
  let f := physicalHeatVector tb x
  let g := physicalHeatVector tb y
  let p := T (W g)
  have hDiffTest : physicalHeatSmoothedKernel tb W (x,y) - physicalHeatSmoothedKernel tb V (x,y) =
      ⟪f,V (S (H p))⟫_ℂ := by
    change ⟪f,W g⟫_ℂ - ⟪f,V g⟫_ℂ = _
    rw [← inner_sub_right, ← ContinuousLinearMap.sub_apply, hDiff]
    rfl
  rw [hDiffTest, ← physicalHeatInner_integral_apply ta V f (H p)]
  have hHP := cutoffResidualIncrement_ae_eq_integral hm hr hr₁ hα.le hα₁ hb hb₁ p
  have hP : ⇑p =ᵐ[(volume : Measure UnitTorus)] fun v ↦ physicalHeatSmoothedKernel tb W (v,y) :=
    physicalHeat_apply_eventuallyEq_inner tb (W g)
  apply integral_congr_ae
  filter_upwards [hHP] with u hu
  change ⟪f,V (physicalHeatVector ta u)⟫_ℂ * (H p) u = _
  rw [hu, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hP] with v hv
  rw [hv, mul_assoc]

set_option maxHeartbeats 850000 in
theorem physicalMixedHeatKernel_resmooth_left {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (V : UnitTorusOperator) (x y : UnitTorus) :
    ⟪physicalHeatVector (add_pos hs ht) x,V (physicalHeatVector ht y)⟫_ℂ =
      ∫ z, torusHeatKernel 1 s (x,z) * physicalHeatSmoothedKernel ht V (z,y) := by
  let A (z : UnitTorus) := torusHeatKernel 1 s (x,z) • physicalHeatVector ht z
  let v := V (physicalHeatVector ht y)
  have hA : Continuous A := ((physicalHeatKernelContinuous s hs).continuous.comp
    (continuous_const.prodMk continuous_id)).smul (continuous_physicalHeatVector ht)
  have hAi : Integrable A := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← physicalHeatVector_integral_smul hs ht x]
  change ⟪∫ z, A z,v⟫_ℂ = _
  have hConj : (∫ z, conj ⟪v,A z⟫_ℂ) = conj (∫ z, ⟪v,A z⟫_ℂ) :=
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hAi.const_inner v)
  rw [← inner_conj_symm (𝕜 := ℂ) (∫ z, A z) v, ← integral_inner (𝕜 := ℂ) hAi v, ← hConj]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  change conj ⟪v,A z⟫_ℂ = _
  rw [inner_conj_symm]
  change ⟪torusHeatKernel 1 s (x,z) • physicalHeatVector ht z,v⟫_ℂ = _
  rw [inner_smul_left]
  change conj (torusHeatKernel 1 s (x,z)) * physicalHeatSmoothedKernel ht V (z,y) = _
  rw [show conj (torusHeatKernel 1 s (x,z)) = torusHeatKernel 1 s (x,z) from Complex.conj_ofReal _]

end FixedMass
