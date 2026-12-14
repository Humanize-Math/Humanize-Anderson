import FixedMass.PhysicalCumulantClock
import FixedMass.PhysicalHeatCumulantSymmetry
import FixedMass.PhysicalCumulantWeightedJump

/-! Ordinary physical cumulants of a prefix of the screening schedule,
evaluated at a fixed output heat time. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalOrdinaryScheduleCumulant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (U : ScreeningPotentialSection Ω) (L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
    (k : ℕ) (s : ℝ) :
    (Fin k × Bool → UnitTorus) → ℂ :=
  let μ := physicalScreeningProductLaw P L Q
  let W := physicalScreeningOnProduct m hm U Q
  physicalHeatCumulant μ ht (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀ W.operator s)

theorem measurable_physicalOrdinaryScheduleCumulant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (U : ScreeningPotentialSection Ω) (L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
    (k : ℕ) (s : ℝ) :
    Measurable (physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm ht U L Q k s) := by
  let W := physicalScreeningOnProduct m hm U Q
  have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr s) :=
    cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)
  unfold physicalOrdinaryScheduleCumulant ordinaryEffectivePath
  rw [hK]
  exact measurable_physicalHeatCumulant (physicalScreeningProductLaw P L Q) ht _ (fun _ f ↦
    measurable_effectivePotential_total_apply W.operator W.bound_nonneg W.operator_norm_le
      W.operator_measurable m (cutoffTime r₀ s) hm (cutoffTime_pos hr s) f)

theorem physicalOrdinaryScheduleCumulant_eq_radius {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ t r : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (ht : 0 < t) (hr : 0 < r)
    (U : ScreeningPotentialSection Ω) (L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
    (k : ℕ) (s : ℝ) (hRadius : Real.exp s*r₀ = r) :
    physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm ht U L Q k s =
      physicalHeatCumulant (physicalScreeningProductLaw P L Q) ht
        (physicalScreenedCumulantOperatorSlots hm hr (fun _ : Fin k ↦ false)
          (physicalScreeningOnProduct m hm U Q)) := by
  have hτ : cutoffTime r₀ s = r^2 := by rw [cutoffTime_eq_clockRadius_sq,hRadius]
  have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m (r^2) hm (pow_pos hr 2) := by
    change cutoffGreenPath m hm (cutoffTime r₀ s) = _
    rw [hτ,cutoffGreenPath_of_pos hm (pow_pos hr 2)]
  unfold physicalOrdinaryScheduleCumulant ordinaryEffectivePath physicalScreenedCumulantOperatorSlots
  rw [hK]
  rfl

end FixedMass

