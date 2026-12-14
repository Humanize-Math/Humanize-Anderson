import FixedMass.CumulantProjectedMeasurability
import FixedMass.PhysicalArityProfileValidMarks
import FixedMass.PhysicalScreenedClockGap

/-! Measurability of the actual weighted projected norm on a frozen
screened piece at its own evolving heat scale. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalProjectedNormMeasurabilityUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2100000 in
theorem measurable_physicalProjectedNorm_validInterval {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ α δ ε B a b : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hδ : 0 < δ)
    (hε : 0 < ε) (hB : 0 ≤ B) (strength counterterm L : ℝ)
    {n : ℕ} (Q : Fin n → ScreeningRadius) (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    let μ := physicalScreeningProductLaw P L Q
    let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm U₀ Q
    let Uraw := physicalScreeningOnProduct m hm U₀ Q
    let r (s : ℝ) := Real.exp s*r₀
    let V := ordinaryEffectivePath hm r₀ U.operator
    let raw := ordinaryEffectivePath hm r₀ Uraw.operator
    (r b)^2 ≤ (1+δ/2)*(r a)^2 →
    (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos a) hr₀) (3*δ) (U.operator ω)) →
    Measurable (fun s : Icc a b ↦ ordinaryCumulantNorm k (r s.1)
      (removeCumulantDiagonal (α*cutoffTime r₀ s.1)
        (physicalRelativeCumulant μ (mul_pos hα (cutoffTime_pos hr₀ s.1))
          (fun _ : Fin k ↦ raw s.1) e))) := by
  intro μ U₀ U Uraw r V raw hRatio hPost
  let c := δ/(r b)^2
  have hr (s : ℝ) : 0 < r s := mul_pos (Real.exp_pos _) hr₀
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos (hr b))
  have hGap := physicalScreenedClock_closedInterval_gap hm hr₀ hδ U hRatio hPost
  obtain ⟨D,hD,hLocal⟩ := @ScreeningPotentialSection.exists_local_logScale_bounds
    _ _ U m r₀ a b c hm hr₀ hc hGap
  have hBounds (s : ℝ) (hs : s ∈ Icc a b) :
      (∀ ω, IsUnit (1 - U.operator ω * cutoffGreenLog m hm r₀ s)) ∧ (∀ ω, ‖V s ω‖ ≤ D) := by
    obtain ⟨d,hd,hUnit,hVb,_⟩ := hLocal s hs
    have hsd : s ∈ Metric.ball s d := Metric.mem_ball_self hd
    exact ⟨hUnit s hsd,hVb s hsd⟩
  let S := Icc a b
  let u := α*cutoffTime r₀ a/2
  have hu : 0 < u := div_pos (mul_pos hα (cutoffTime_pos hr₀ a)) (by norm_num)
  let t (s : S) := α*cutoffTime r₀ s.1
  have ht : Measurable t := ((continuous_const.mul ((continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)))))).measurable
  have ht₀ (s : S) : u < t s := by
    have hm : cutoffTime r₀ a ≤ cutoffTime r₀ s.1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.2.1 (by norm_num))) (sq_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_left hm hα.le
    have h₂ := mul_pos hα (cutoffTime_pos hr₀ a)
    dsimp only [u,t]
    linarith
  let X (s : S) := physicalRelativeCumulant μ (hu.trans (ht₀ s)) (fun _ : Fin k ↦ V s.1) e
  have hX : Measurable (uncurry X) :=
    measurable_physicalRelativeCumulant_movingHeat_closedInterval μ hm hr₀ hu U.bound_nonneg U.operator
      U.operator_norm_le U.operator_measurable (fun s hs ↦ (hBounds s hs).1)
      e t ht ht₀
  have hrM : Measurable (fun s : S ↦ r s.1) :=
    ((Real.continuous_exp.comp continuous_subtype_val).mul continuous_const).measurable
  have hM := measurable_scaledProjectedCumulantNorm_parameter X hX (fun s : S ↦ r s.1) t
    hrM ht (4-2*(k : ℤ))
  have hEq (s : S) : X s = physicalRelativeCumulant μ (mul_pos hα (cutoffTime_pos hr₀ s.1))
      (fun _ : Fin k ↦ raw s.1) e :=
    physicalRelativeCumulant_validEffectivePath P L Q hm (mul_pos hα (cutoffTime_pos hr₀ s.1)) U₀ s.1 e
  change Measurable (fun s : S ↦ ordinaryCumulantNorm k (r s.1) (removeCumulantDiagonal (t s) (X s))) at hM
  simp_rw [hEq] at hM
  exact hM

end FixedMass

