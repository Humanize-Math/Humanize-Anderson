import FixedMass.PhysicalMarkedClockResidualBound
import FixedMass.PhysicalMarkedClockFields
import FixedMass.PhysicalArityClockFixedHeat
import FixedMass.PhysicalArityMassModels

/-! The marked residual is controlled by its mixed defect and the
ordinary mean cancellation on the very same physical prefix law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedResidualReadoutUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_physicalMarkedClockResidual_bound_of_ordinary_clock {m α : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r₀ ε Bclamp δ : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hCl : 0 ≤ Bclamp) (hδ : 0 < δ)
      (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
      {t u v s X Y B J : ℝ} (ht : 0 < t) (hY : 0 ≤ Y) (hB : 0 ≤ B),
      let μ := physicalScreeningProductLaw P L q
      let init := clampedScreeningInitial hCl strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm init q
      let raw := physicalScreeningOnProduct m hm init q
      let r (w : ℝ) := r₀*Real.exp w
      let hr (w : ℝ) := mul_pos hr₀ (Real.exp_pos w)
      let hₛ := mul_pos hα (cutoffTime_pos hr₀ s)
      let Vraw := ordinaryEffectivePath hm r₀ raw.operator s
      let a := ((r s)^2:ℝ)*physicalArityFullMass μ ht Vraw 1
      let b := physicalArityFullMass μ ht Vraw 2
      let j := physicalMarkedClockMass μ (r₀ := r₀) hm U.operator s
      let E := physicalMarkedMixedClockDefect (r₀ := r₀) μ hm hₛ U.operator s
      (r v)^2 ≤ (1+δ/2)*(r u)^2 →
      (∀ ω, physicalScreeningGapAt m hm (hr u) (3*δ) (U.operator ω)) → s ∈ Icc u v →
      r s ≤ 1 → (r s)^2 ≤ 1/2 →
      scaledCumulantNorm (-2) (r s) E ≤ X → ‖a+(heatContractionConstant:ℂ)*b‖ ≤ Y → ‖b‖ ≤ B → ‖j‖ ≤ J →
      ‖physicalMarkedClockResidual μ hm hr₀ ht U.operator s‖ ≤ C*(X+Y*J+(r s)^2*B*J) := by
  obtain ⟨C,hC,hRead⟩ := exists_physicalMarkedClockResidual_bound_of_profiles hm hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W r₀ ε Bclamp δ hr₀ hε hCl hδ strength counterterm L n q t u v s X Y B J ht hY hB
    μ init U raw r hr hₛ Vraw a b j E hRatio hPost hs hr₁ hr₂ hX hO hb hj
  have hrM : Monotone r := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hGap (ω) : physicalScreeningGapAt m hm (hr s) δ (U.operator ω) :=
    physicalScreeningGapAt_between hm (hr u) (hr s) hδ (hrM hs.1)
      ((pow_le_pow_left₀ (hr s).le (hrM hs.2) 2).trans hRatio) _ (hPost ω)
  obtain ⟨D,hD,hI,hV,hJ,hVm,hJm⟩ := U.exists_clockEffectiveFields_bounds hm hr₀ hδ s hGap
  let V := ordinaryEffectivePath hm r₀ U.operator s
  let e := torusOperatorMode 1 (0:Grid 4)
  have hτ : cutoffTime r₀ s = (r s)^2 := cutoffTime_eq_logRadius_sq _ _
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  have hTest : physicalArityFullMass μ hₛ V 1 = ∫ ω,kernelPair (V ω) e e ∂μ := by
    simpa only [e,torusOperatorFourierBasis_apply] using physicalArityFullMass_one_eq_testedMean μ hₛ hD V hVm hV
  have hClock := physicalArityFullMass_clock_eq_fixedHeat (P := P) hm hr₀ hα hδ ht init L q
    (by simpa only [r,mul_comm r₀] using hRatio) (by simpa only [mul_comm r₀] using hPost) s hs
  have ha : ((cutoffTime r₀ s:ℝ):ℂ)*(∫ ω,kernelPair (V ω) e e ∂μ) = a := by
    calc
      _ = ((r s)^2:ℝ)*physicalArityFullMass μ hₛ V 1 := congrArg₂ (·*·) (congrArg Complex.ofReal hτ) hTest.symm
      _ = a := congrArg (fun w : ℂ => ((r s)^2:ℝ)*w) hClock.1
  have hb' : physicalArityFullMass μ hₛ V 2 = b := hClock.2
  have hO' : ‖((cutoffTime r₀ s:ℝ):ℂ)*(∫ ω,kernelPair (V ω) e e ∂μ)+
      (heatContractionConstant:ℂ)*physicalArityFullMass μ hₛ V 2‖ ≤ Y := by rw [ha,hb']; exact hO
  have hB' : ‖physicalArityFullMass μ hₛ V 2‖ ≤ B := by rw [hb']; exact hb
  exact hRead φ W hr₀ hε hCl strength counterterm L q hD ht hY hB hr₁ hr₂ hI hV hJ hX hO' hB' hj

end FixedMass
