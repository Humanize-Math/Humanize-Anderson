import FixedMass.RegionalPointwiseKernel
import FixedMass.PhysicalHeatMarkedKernelUniformComparison
import FixedMass.EffectiveScreeningLaw

/-! Uniform normalized slot bounds and spatial localization of the
literal heat-smoothed marked response kernel. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1650000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

def scaledMarkedKernelSlot {m r α : ℝ} (hm : 0 < m) (hr : 0 < r) (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) (x y : UnitTorus) (p : Ω) : ℂ :=
  (↑(r^4) : ℂ) * physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr))
    (effectiveMarked (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)) (x,y)

theorem measurable_scaledMarkedKernelSlot {m r α : ℝ} (hm : 0 < m) (hr : 0 < r) (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) (x y : UnitTorus) :
    Measurable (scaledMarkedKernelSlot hm hr hα U x y) := by
  let V (p : Ω) : UnitTorusOperator :=
    effectiveMarked (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let u := physicalHeatVector ht y
  let v := innerSL ℂ (physicalHeatVector ht x)
  have hV : Measurable (fun p ↦ V p u) :=
    (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) u).snd.fst
  have h : Measurable (fun p : Ω ↦ v (V p u)) := v.continuous.measurable.comp hV
  change Measurable (fun p : Ω ↦ (↑(r^4) : ℂ) * v (V p u))
  exact measurable_const.mul h
theorem exists_scaledMarkedKernelSlot_decay {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (p : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator p) → ∀ x y : UnitTorus,
      ‖scaledMarkedKernelSlot hm hr hα U x y p‖ ≤ B * Real.exp (-γ*(dist x y/r)) := by
  obtain ⟨B,γ,hB,hγ,hDecay⟩ := exists_physicalHeatSmoothedMarkedKernel_exponential_decay hm hδ hα
  refine ⟨B,γ,hB,hγ,?_⟩
  intro Ω _ r hr hr₁ hπr hTime U p hGap x y
  rw [scaledMarkedKernelSlot,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hr.le 4)]
  exact (mul_le_mul_of_nonneg_left (hDecay hr hr₁ hπr hTime U p hGap x y) (pow_nonneg hr.le 4)).trans_eq
    (by field_simp [hr.ne'])

theorem exists_regionalMarkedKernelSlot_error_uniform {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {B r R M : ℝ} (hB : 0 ≤ B) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ M → ∀ (strength ε counterterm : ℝ) (q : Fin n → ScreeningRadius),
      R + screeningScheduleInputReach q ≤ M →
      ∀ (z x y : UnitTorus), dist x z ≤ R / (32 * Real.pi) → dist y z ≤ R / (32 * Real.pi) →
      ∀ p : Ω × (Fin n → UnitTorusCandidate),
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let V := regionalPointwiseScreening m hm hB strength ε counterterm q z R M U.bound
      let p' := regionalPointwiseInput φ W ε q z R M p
      physicalScreeningGapAt m hm hr δ (U.operator p) →
      ‖scaledMarkedKernelSlot hm hr hα U x y p - scaledMarkedKernelSlot hm hr hα V x y p'‖ ≤
        B₀ * Real.exp (-γ*(R/r)) := by
  obtain ⟨B₀,γ,hB₀,hγ,hCompare⟩ := exists_physicalHeatSmoothedMarkedKernel_comparison_uniform hm hδ hα
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro n φ W B r R M hB hr hr₁ hπr hTime hRadius hM strength ε counterterm q hReach z x y hx hy
    p U V p' hGap
  let RMap := regionalPointwiseInput φ W ε q z R M
  have hRMap : Measurable RMap := measurable_regionalPointwiseInput φ W ε q z R M hM
  let V' := V.reindex RMap hRMap
  have hOp : V'.operator p = V.operator p' := V.operator_reindex RMap hRMap p
  have hGapV : physicalScreeningGapAt m hm hr δ (V.operator p') :=
    regionalPointwiseScreening_gap φ W hm hr hB strength ε counterterm q z hM hReach p hGap
  have hGapV' : physicalScreeningGapAt m hm hr δ (V'.operator p) := hOp.symm ▸ hGapV
  have hOn : ∀ᵐ w ∂(volume : Measure UnitTorus), w ∈ Metric.closedBall z R →
      V'.value (p,w) = U.value (p,w) :=
    ae_of_all _ (regionalPointwiseScreening_eq_on_ball φ W m hm hB strength ε counterterm q z
      hM hReach U.bound p)
  have h := hCompare hr hr₁ hπr hTime hRadius z x y hx hy U V' p p hGap hGapV' hOn
  have hOrig : scaledMarkedKernelSlot hm hr hα V' x y p = scaledMarkedKernelSlot hm hr hα V x y p' := by
    rw [scaledMarkedKernelSlot,scaledMarkedKernelSlot,hOp]
  rw [← hOrig,scaledMarkedKernelSlot,scaledMarkedKernelSlot,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hr.le 4)]
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hr.le 4)).trans_eq
    (by field_simp [hr.ne'])

theorem exists_regionalMarkedKernelSlot_error {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {B r R M : ℝ} (hB : 0 ≤ B) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ M → ∀ (strength ε counterterm : ℝ) (q : Fin n → ScreeningRadius),
      R + screeningScheduleInputReach q ≤ M →
      ∀ (z x y : UnitTorus), dist x z ≤ R / (32 * Real.pi) → dist y z ≤ R / (32 * Real.pi) →
      ∀ p : Ω × (Fin n → UnitTorusCandidate),
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let V := regionalPointwiseScreening m hm hB strength ε counterterm q z R M U.bound
      let p' := regionalPointwiseInput φ W ε q z R M p
      physicalScreeningGapAt m hm hr δ (U.operator p) →
      ‖scaledMarkedKernelSlot hm hr hα U x y p - scaledMarkedKernelSlot hm hr hα V x y p'‖ ≤
        B₀ * Real.exp (-γ*(R/r)) := by
  obtain ⟨B₀,γ,hB₀,hγ,h⟩ := exists_regionalMarkedKernelSlot_error_uniform (P := P) hm hδ hα
  exact ⟨B₀,γ,hB₀,hγ,@h n⟩

end FixedMass
