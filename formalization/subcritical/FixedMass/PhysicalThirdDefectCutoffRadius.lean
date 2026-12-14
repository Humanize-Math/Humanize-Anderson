import FixedMass.PhysicalThirdDefectIntervalSource
import FixedMass.PhysicalCumulantClock

/-! The third defect evaluated at a physical cutoff radius and any
positive exterior observation heat. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalThirdDefectCutoffRadiusUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalThirdDefectAtHeat_eq_of_time_eq {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ t u : ℝ} (hm : 0 < m) (ht : 0 < t) (hu : 0 < u) (h : t = u)
    (U : Ω → UnitTorusOperator) (s : ℝ) :
    physicalThirdDefectAtHeat P (r₀ := r₀) hm ht U s =
      physicalThirdDefectAtHeat P (r₀ := r₀) hm hu U s := by
  subst u
  rfl

theorem ordinaryEffectivePath_eq_atRadius {Ω : Type*} [MeasurableSpace Ω]
    {m r₀ r : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hr : 0 < r)
    (U : Ω → UnitTorusOperator) (s : ℝ) (h : Real.exp s*r₀ = r) :
    ordinaryEffectivePath hm r₀ U s = effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ U := by
  have hτ : cutoffTime r₀ s = r^2 := (cutoffTime_eq_clockRadius_sq r₀ s).trans (congrArg (·^2) h)
  have he : cutoffGreenLog m hm r₀ s = cutoffGreen m (r^2) hm (pow_pos hr 2) := by
    change cutoffGreenPath m hm (cutoffTime r₀ s) = _
    rw [hτ,cutoffGreenPath_of_pos hm (pow_pos hr 2)]
  unfold ordinaryEffectivePath
  rw [he]
  rfl

theorem physicalThirdDefectAtHeat_eq_atRadius {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ r t : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hr : 0 < r) (ht : 0 < t)
    (U : Ω → UnitTorusOperator) (s : ℝ) (h : Real.exp s*r₀ = r) :
    let V := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ U
    physicalThirdDefectAtHeat P (r₀ := r₀) hm ht U s =
      fun z ↦ physicalRelativeCumulant P ht (fun _ : Fin 3 ↦ V) taggedThirdCompleteEndpointOrder4.symm z -
        (physicalArityFullMass P ht V 2)^2*physicalThirdTreeAtHeat t (r^2) z := by
  intro V
  unfold physicalThirdDefectAtHeat
  rw [ordinaryEffectivePath_eq_atRadius hm hr₀ hr U s h,cutoffTime_eq_clockRadius_sq,h]

end FixedMass
