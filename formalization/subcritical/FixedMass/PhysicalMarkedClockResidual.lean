import FixedMass.PhysicalMarkedZeroModeRegular
import FixedMass.PhysicalCumulantMassRegular
import FixedMass.CovarianceCoefficient

/-! The exact scalar marked drift residual is integrable over each
closed interval of the frozen physical path. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedClockResidual {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {m r₀ t : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (U : Ω → UnitTorusOperator)
    (s : ℝ) : ℂ :=
  let b := physicalArityFullMass P ht (ordinaryEffectivePath hm r₀ U s) 2
  let j := physicalMarkedClockMass P (r₀ := r₀) hm U s
  physicalMarkedClockMassDerivative P hm hr U s-2*(heatContractionConstant:ℂ)*b*j

theorem physicalMarkedClockResidual_eq_of_heat {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t u s M : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hu : 0 < u) (hM : 0 ≤ M) (U : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω => ordinaryEffectivePath hm r₀ U s ω f))
    (hVb : ∀ ω, ‖ordinaryEffectivePath hm r₀ U s ω‖ ≤ M) :
    physicalMarkedClockResidual P hm hr ht U s = physicalMarkedClockResidual P hm hr hu U s := by
  unfold physicalMarkedClockResidual
  rw [physicalArityFullMass_two_eq_of_heat P ht hu hM (ordinaryEffectivePath hm r₀ U s) hV hVb]

set_option maxHeartbeats 1300000 in
theorem physicalMarkedClockResidual_closedInterval {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t a b M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hab : a ≤ b) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ u) (U ω)‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D)) :
    let B (s : ℝ) := physicalArityFullMass P ht (ordinaryEffectivePath hm r₀ U s) 2
    let J := physicalMarkedClockMass P (r₀ := r₀) hm U
    let E := physicalMarkedClockResidual P hm hr ht U
    ContinuousOn B (Icc a b) ∧ ContinuousOn J (Icc a b) ∧ IntervalIntegrable E volume a b ∧
      ∀ s ∈ Icc a b, HasDerivAt J (2*(heatContractionConstant:ℂ)*B s*J s+E s) s := by
  intro B J E
  let S := Icc a b
  let ρ (s : ℝ) : S := ⟨max a (min b s),le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hρ : Measurable ρ :=
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _).measurable
  have hρEq (s : ℝ) (hs : s ∈ Ioc a b) : (ρ s).1 = s := by
    change max a (min b s) = s
    rw [min_eq_right hs.2,max_eq_right hs.1.le]
  obtain ⟨hB,_,_,_,_⟩ := physicalArityFullMass_closedInterval_regular 2 P hm hr ht hM hD U hU hApply
    (fun s hs => by
      obtain ⟨d,hd,hI,hV,_,hH⟩ := hLocal s hs
      exact ⟨d,hd,hI,hV,hH⟩)
  obtain ⟨hJ,hDJ,K,hK,hKB⟩ := physicalMarkedClockMass_closedInterval_regular P hm hr hM hD U hU hApply hLocal
  let Y (s : ℝ) := physicalMarkedClockMassDerivative P hm hr U (ρ s).1
  have hYm : Measurable Y := hDJ.comp hρ
  have hYI : IntegrableOn Y (Ioc a b) :=
    (integrable_const K).mono' hYm.aestronglyMeasurable (.of_forall fun s => hKB (ρ s))
  have hDInt : IntervalIntegrable (physicalMarkedClockMassDerivative P hm hr U) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    apply hYI.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
    exact congrArg (physicalMarkedClockMassDerivative P hm hr U) (hρEq s hs)
  have hBC : ContinuousOn B (Icc a b) := continuousOn_iff_continuous_restrict.mpr hB
  have hJC : ContinuousOn J (Icc a b) := continuousOn_iff_continuous_restrict.mpr hJ
  have hRest : IntervalIntegrable (fun s => 2*(heatContractionConstant:ℂ)*B s*J s) volume a b :=
    ((continuousOn_const.mul hBC).mul hJC).intervalIntegrable_of_Icc hab
  refine ⟨hBC,hJC,hDInt.sub hRest,?_⟩
  intro s hs
  obtain ⟨d,hd,hI,hV,hJ,hH⟩ := hLocal s hs
  have h : HasDerivAt J (physicalMarkedClockMassDerivative P hm hr U s) s :=
    physicalMarkedZeroMode_hasDerivAt_frozen P hm hr hd hM hD U hU hApply hI hV hJ hH
  apply h.congr_deriv
  dsimp only [E,physicalMarkedClockResidual,B,J]
  ring

end FixedMass
