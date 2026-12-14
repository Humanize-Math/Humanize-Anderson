import FixedMass.PhysicalMarkedMeanUniform
import FixedMass.PhysicalMarkedMixedClockAtRadius
import FixedMass.PhysicalMarkedValidArityFromPoint

/-! Current-radius bounds for the two physical fields and the marked
zero mode on a valid stage. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace ENNReal

noncomputable section
namespace FixedMass

local instance physicalMarkedClockFieldsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem ScreeningPotentialSection.exists_clockEffectiveFields_bounds {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) {m r₀ δ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hδ : 0 < δ) (s : ℝ)
    (hGap : ∀ ω, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ (U.operator ω)) :
    let K := cutoffGreenLog m hm r₀ s
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let J := effectiveMarked K ∘ U.operator
    ∃ B : ℝ, 0 ≤ B ∧ (∀ ω, IsUnit (1-U.operator ω*K)) ∧
      (∀ ω, ‖V ω‖ ≤ B) ∧ (∀ ω, ‖J ω‖ ≤ B) ∧
      (∀ f, Measurable (fun ω => V ω f)) ∧ (∀ f, Measurable (fun ω => J ω f)) := by
  intro K V J
  let r := r₀*Real.exp s
  have hr : 0 < r := mul_pos hr₀ (Real.exp_pos s)
  have hK : K = cutoffGreen m (r^2) hm (pow_pos hr 2) := cutoffGreenLog_eq_of_radius hm hr₀ hr rfl
  let d := δ/r^2
  have hd : 0 < d := div_pos hδ (sq_pos_of_pos hr)
  let Bv := U.bound+U.bound^2*d⁻¹
  let Bj := (1+U.bound*d⁻¹)^2
  let B := max Bv Bj
  have hBv : 0 ≤ Bv := add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hd.le))
  have hI (ω : Ω) : IsUnit (1-U.operator ω*K) := by
    rw [hK]
    exact screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2) hd _ (U.operator_inner_symmetric ω) (hGap ω)
  have hV : V = effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ U.operator := by
    funext ω
    change effectivePotential K (U.operator ω) = _
    rw [hK]
    rfl
  have hJ : J = effectiveMarked (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ U.operator := by
    change effectiveMarked K ∘ U.operator = _
    rw [hK]
  rw [hV,hJ]
  refine ⟨B,hBv.trans (le_max_left _ _),hI,?_,?_,?_,?_⟩
  · intro ω
    have h := (effective_fields_norm_le hm (pow_pos hr 2) hd _ (U.operator_inner_symmetric ω) (hGap ω)).1
    exact h.trans ((add_le_add (U.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) 2) (inv_nonneg.mpr hd.le))).trans (le_max_left _ _))
  · intro ω
    have h := (effective_fields_norm_le hm (pow_pos hr 2) hd _ (U.operator_inner_symmetric ω) (hGap ω)).2
    exact h.trans ((pow_le_pow_left₀ (by dsimp only [d]; positivity) (add_le_add_left
      (mul_le_mul_of_nonneg_right (U.operator_norm_le ω) (inv_nonneg.mpr hd.le)) _) 2).trans (le_max_right _ _))
  · intro f
    exact (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst
  · intro f
    exact (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedClock_zeroMode_and_mean_le {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {r₀ : ℝ} (hr₀ : 0 < r₀) (U : ScreeningPotentialSection Ω) (s : ℝ),
      let r := r₀*Real.exp s
      let hr := mul_pos hr₀ (Real.exp_pos s)
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let J := effectiveMarked (cutoffGreenLog m hm r₀ s) ∘ U.operator
      let F (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (J ω) z ∂μ
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      ‖physicalMarkedClockMass μ (r₀ := r₀) hm U.operator s‖ ≤ B ∧
        scaledCumulantNorm 0 r (meanRelativeKernel F) ≤ B := by
  obtain ⟨C,hC,hMass⟩ := exists_norm_integral_physicalMarkedZeroMode_le hm hδ hα
  obtain ⟨D,hD,hMean⟩ := exists_scaledCumulantNorm_physicalMarkedMean_le hm hδ hα
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro Ω _ μ _ r₀ hr₀ U s r hr ht J F hr₁ hπ hTime hGap
  have hτ : cutoffTime r₀ s = r^2 := cutoffTime_eq_logRadius_sq _ _
  have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m (r^2) hm (pow_pos hr 2) :=
    cutoffGreenLog_eq_of_radius hm hr₀ hr rfl
  constructor
  · rw [physicalMarkedClockMass,hK]
    exact (hMass μ hr hr₁ hπ hTime U hGap).2.trans (le_max_left _ _)
  · have hF : F = fun z : UnitTorus × UnitTorus => ∫ ω,physicalHeatSmoothedKernel
        (mul_pos hα (sq_pos_of_pos hr)) (effectiveMarked (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω)) z ∂μ := by
      funext z
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      change physicalHeatSmoothedKernel ht (effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω)) z = _
      rw [hK]
      have hEq : α*cutoffTime r₀ s = α*r^2 := congrArg (α*·) hτ
      have hAux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a=b) (A : UnitTorusOperator) :
          physicalHeatSmoothedKernel ha A z = physicalHeatSmoothedKernel hb A z := by
        subst b
        rfl
      exact hAux ht (mul_pos hα (sq_pos_of_pos hr)) hEq _
    rw [hF]
    exact (hMean μ hr hr₁ hπ hTime U hGap).trans (le_max_right _ _)

end FixedMass
