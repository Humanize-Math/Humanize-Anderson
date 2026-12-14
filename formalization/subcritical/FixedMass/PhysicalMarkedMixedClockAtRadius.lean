import FixedMass.PhysicalMarkedMixedValidJump
import FixedMass.PhysicalMarkedMixedIntervalSource
import FixedMass.PhysicalNonlinearFrozenMoments

/-! Identification of the clock defect with the common-radius formula
used at an inserted screening stage. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem cutoffGreenLog_eq_of_radius {m r₀ r s : ℝ} (hm : 0 < m)
    (hr₀ : 0 < r₀) (hr : 0 < r) (h : r = r₀*Real.exp s) :
    cutoffGreenLog m hm r₀ s = cutoffGreen m (r^2) hm (pow_pos hr 2) := by
  have hτ : cutoffTime r₀ s = r^2 := by rw [cutoffTime_eq_logRadius_sq,← h]
  rw [cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr₀ s)]
  have hTime {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u=v) :
      cutoffGreen m u hm hu = cutoffGreen m v hm hv := by
    subst v
    rfl
  exact hTime (cutoffTime_pos hr₀ s) (pow_pos hr 2) hτ

theorem physicalMarkedClockMass_eq_atRadius {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ r s : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hr : 0 < r)
    (U : Ω → UnitTorusOperator) (h : r = r₀*Real.exp s) :
    let e := torusOperatorMode 1 (0:Grid 4)
    physicalMarkedClockMass P (r₀ := r₀) hm U s =
      ∫ ω,kernelPair (effectiveMarked (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U ω)) e e ∂P := by
  intro e
  rw [physicalMarkedClockMass,cutoffGreenLog_eq_of_radius hm hr₀ hr h]

set_option maxHeartbeats 1500000 in
theorem physicalMarkedMixedClockDefect_eq_atRadius {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ r s t : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hr : 0 < r) (ht : 0 < t)
    (U : ScreeningPotentialSection Ω) (h : r = r₀*Real.exp s) :
    let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
    let e := torusOperatorMode 1 (0:Grid 4)
    let b := physicalArityFullMass P ht (effectivePotential K ∘ U.operator) 2
    let j := ∫ ω,kernelPair (effectiveMarked K (U.operator ω)) e e ∂P
    let S := physicalScreenedCumulantOperatorSlots hm hr physicalMarkedMixedJumpMask U
    physicalMarkedMixedClockDefect (r₀ := r₀) P hm ht U.operator s = fun z =>
      physicalRelativeCumulant P ht S coarseCovarianceOrder z-
        b*j*physicalMarkedMixedTreeFixedHeat true t (r^2) z := by
  intro K e b j S
  have hK : cutoffGreenLog m hm r₀ s = K := cutoffGreenLog_eq_of_radius hm hr₀ hr h
  have hτ : cutoffTime r₀ s = r^2 := by rw [cutoffTime_eq_logRadius_sq,← h]
  have hS : physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U.operator s = S := by
    funext i ω
    have h0 : i.val=0 ↔ i=0 := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    by_cases hi : i=0
    · have hM : physicalMarkedMixedJumpMask i = true := decide_eq_true ((h0).2 hi)
      simp only [physicalMarkedEffectiveSlots,if_pos hi,S,physicalScreenedCumulantOperatorSlots,hM,if_true,hK]
      rfl
    · have hM : physicalMarkedMixedJumpMask i = false := decide_eq_false (mt h0.1 hi)
      simp only [physicalMarkedEffectiveSlots,if_neg hi,S,physicalScreenedCumulantOperatorSlots,hM,
        Bool.false_eq_true,if_false,ordinaryEffectivePath,hK]
      rfl
  have hb : physicalArityFullMass P ht (ordinaryEffectivePath hm r₀ U.operator s) 2 = b := by
    refine congrArg (fun V => physicalArityFullMass P ht V 2) ?_
    funext ω
    change effectivePotential (cutoffGreenLog m hm r₀ s) (U.operator ω) = effectivePotential K (U.operator ω)
    rw [hK]
  have hj : physicalMarkedClockMass P (r₀ := r₀) hm U.operator s = j :=
    physicalMarkedClockMass_eq_atRadius P hm hr₀ hr U.operator h
  funext z
  change physicalRelativeCumulant P ht (physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U.operator s)
    coarseCovarianceOrder z-
      physicalArityFullMass P ht (ordinaryEffectivePath hm r₀ U.operator s) 2*
        physicalMarkedClockMass P (r₀ := r₀) hm U.operator s*
        physicalMarkedMixedTreeFixedHeat true t (cutoffTime r₀ s) z = _
  rw [hS,hb,hj,hτ]

end FixedMass
