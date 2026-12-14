import FixedMass.PhysicalMarkedMeanShape
import FixedMass.PhysicalMarkedZeroModeBound
import FixedMass.StationaryMeanRelativeConvolution

/-! Uniform weighted norm of the expected marked kernel from actual
screened spatial decay. This controls the full marked mean in its
binary source before projection. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem markedMean_weight_mul_exp_le {γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    (1+x)^8*Real.exp (-(γ*x)) ≤ (1+(γ/16)⁻¹)^8*Real.exp (-(γ/2*x)) := by
  let c := γ/16
  have hc : 0 < c := by dsimp only [c]; positivity
  have hcx : c*x ≤ Real.exp (c*x) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hone : 1 ≤ Real.exp (c*x) := Real.one_le_exp_iff.mpr (mul_nonneg hc.le hx)
  have hx' : x ≤ c⁻¹*Real.exp (c*x) := by
    have h := mul_le_mul_of_nonneg_left hcx (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at h
  have hP : (1+x)^8 ≤ ((1+c⁻¹)*Real.exp (c*x))^8 := by
    apply pow_le_pow_left₀ (by positivity)
    exact (add_le_add hone hx').trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right hP (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  congr 2
  dsimp only [c]
  push_cast
  ring

set_option maxHeartbeats 1300000 in
theorem exists_scaledCumulantNorm_meanRelativeKernel_le_of_exp {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r B : ℝ}, 0 < r → 0 ≤ B →
      ∀ F : UnitTorus × UnitTorus → ℂ, Measurable F →
      (∀ y : UnitTorus, ‖F (0,y)‖ ≤ B*r⁻¹^4*Real.exp (-(γ*(dist y 0/r)))) →
      scaledCumulantNorm 0 r (meanRelativeKernel F) ≤ C*B := by
  obtain ⟨D,hD,hMass⟩ := exists_unitTorus_integral_exp_distance_le_all_scales (show 0 < γ/2 by positivity)
  let C := (1+(γ/16)⁻¹)^8*D
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro r B hr hB F hF hBound
  let g (y : UnitTorus) := uvScaledRelativeWeight r 8 y*‖F (0,y)‖
  let w (y : UnitTorus) := Real.exp (-(γ/2*(dist y 0/r)))
  let a := B*r⁻¹^4*(1+(γ/16)⁻¹)^8
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hg (y : UnitTorus) : 0 ≤ g y := by
    change 0 ≤ uvScaledRelativeWeight r 8 y*‖F (0,y)‖
    unfold uvScaledRelativeWeight
    positivity
  have hPoint (y : UnitTorus) : g y ≤ a*w y := by
    let x := dist y 0/r
    have hx : 0 ≤ x := div_nonneg dist_nonneg hr.le
    change (1+x)^8*‖F (0,y)‖ ≤ a*w y
    refine (mul_le_mul_of_nonneg_left (hBound y) (pow_nonneg (by positivity) _)).trans ?_
    calc
      _ = (B*r⁻¹^4)*((1+x)^8*Real.exp (-(γ*x))) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (markedMean_weight_mul_exp_le hγ hx) (by positivity : 0 ≤ B*r⁻¹^4)
        dsimp only [a,w]
        exact h.trans_eq (by ring)
  have hwC : Continuous w := by dsimp only [w]; fun_prop
  have hwI : Integrable w := hwC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgM : Measurable g := by
    have hW : Continuous (uvScaledRelativeWeight r 8 (L := 1)) := by unfold uvScaledRelativeWeight; fun_prop
    exact hW.measurable.mul ((hF.comp (measurable_const.prodMk measurable_id)).norm)
  have hgI : Integrable g := (hwI.const_mul a).mono' hgM.aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_of_nonneg (hg y)]; exact hPoint y)
  let e := MeasurableEquiv.funUnique (Fin 1) UnitTorus
  have he : MeasurePreserving e volume volume := measurePreserving_funUnique (volume : Measure UnitTorus) (Fin 1)
  have hEq : scaledCumulantNorm 0 r (meanRelativeKernel F) = ∫ y,g y := by
    unfold scaledCumulantNorm
    rw [zpow_zero,one_mul]
    simp only [uvScaledExteriorWeight_oneSlot_eq,meanRelativeKernel]
    exact he.integral_comp' g
  rw [hEq]
  have hMass' : (∫ y,w y) ≤ D*r^4 := by
    simpa only [w,dist_comm,neg_mul] using hMass hr (0:UnitTorus)
  calc
    _ ≤ ∫ y,a*w y := integral_mono hgI (hwI.const_mul a) hPoint
    _ = a*(∫ y,w y) := integral_const_mul _ _
    _ ≤ a*(D*r^4) := mul_le_mul_of_nonneg_left hMass' ha
    _ = _ := by dsimp only [a,C]; field_simp [hr.ne'] <;> ring

set_option maxHeartbeats 1300000 in
theorem exists_scaledCumulantNorm_physicalMarkedMean_le {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let F (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)) z ∂P
      scaledCumulantNorm 0 r (meanRelativeKernel F) ≤ C := by
  obtain ⟨B,γ,hB,hγ,hDecay⟩ := exists_physicalHeatSmoothedMarkedKernel_exponential_decay hm hδ hα
  obtain ⟨D,hD,hMass⟩ := exists_scaledCumulantNorm_meanRelativeKernel_le_of_exp hγ
  refine ⟨D*B,mul_nonneg hD hB,?_⟩
  intro Ω _ P _ r hr hr₁ hπ hTime U hGap K ht F
  let J (ω : Ω) := effectiveMarked K (U.operator ω)
  have hJ (f : UnitTorusL2) : Measurable (fun ω => J ω f) :=
    (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst
  have hF : Measurable F := (measurable_physicalHeatKernelField ht J hJ).stronglyMeasurable.integral_prod_right'.measurable
  apply hMass hr hB F hF
  intro y
  have h := hGap.mono fun ω hω => hDecay hr hr₁ hπ hTime U ω hω 0 y
  have h' := norm_integral_le_of_norm_le_const (μ := P) h
  simpa only [F,measureReal_univ_eq_one,mul_one,dist_comm,neg_mul] using h'

end FixedMass
