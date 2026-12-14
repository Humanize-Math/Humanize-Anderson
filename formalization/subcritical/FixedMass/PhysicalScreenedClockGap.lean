import FixedMass.PhysicalScreeningFlowGap
import FixedMass.ScreeningPhysicalScaleGap
import FixedMass.PhysicalCumulantClock

/-! Uniform coercivity on each closed frozen interval from the gap at
its incoming screening step. -/

open MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalScreenedClockGapUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScreenedClock_closedInterval_gap {Ω : Type*} [MeasurableSpace Ω]
    {m r₀ δ a b : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω)
    (hRatio : (Real.exp b*r₀)^2 ≤ (1+δ/2)*(Real.exp a*r₀)^2)
    (hEntry : ∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos a) hr₀) (3*δ) (U.operator ω))
    (s : ℝ) (hs : s ∈ Icc a b) (ω : Ω) (f : UnitTorusDomain) :
    (δ/(Real.exp b*r₀)^2)*‖(f : UnitTorusL2)‖^2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)
        (U.operator ω) f⟫_ℂ).re := by
  let r (s : ℝ) := Real.exp s*r₀
  have hr (s : ℝ) : 0 < r s := mul_pos (Real.exp_pos _) hr₀
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hBounds : (r s)^2 ≤ (r b)^2 := pow_le_pow_left₀ (hr s).le (hMon hs.2) _
  have hg := physicalScreeningGapAt_between hm (hr a) (hr s) hδ (hMon hs.1)
    (hBounds.trans hRatio) (U.operator ω) (hEntry ω) f
  have hLower : δ/(r b)^2 ≤ δ/(r s)^2 :=
    div_le_div_of_nonneg_left hδ.le (sq_pos_of_pos (hr s)) hBounds
  have hOp {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (h : u = t) :
      screenedOperator m u hm hu (U.operator ω) = screenedOperator m t hm ht (U.operator ω) := by
    subst t
    rfl
  rw [hOp (cutoffTime_pos hr₀ s) (sq_pos_of_pos (hr s)) (cutoffTime_eq_clockRadius_sq r₀ s)]
  exact (mul_le_mul_of_nonneg_right hLower (sq_nonneg _)).trans hg

end FixedMass
