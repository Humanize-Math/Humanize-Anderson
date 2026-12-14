import FixedMass.PhysicalMarkedScreeningFlowGap
import FixedMass.ScreeningPhysicalScaleGap
import FixedMass.PhysicalNonlinearFrozenMoments

/-! A common lower form through a geometric prefix interval, at every
clock time up to the observation. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScreeningGapAt_clockPrefix_form_lower {Ω : Type*} [MeasurableSpace Ω]
    {m r₀ δ a b T : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) (hbT : b ≤ T)
    (hRatio : (r₀*Real.exp b)^2 ≤ (1+δ/2)*(r₀*Real.exp a)^2)
    (hPost : ∀ ω, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos a)) (3*δ) (U.operator ω))
    (s : ℝ) (hs : s ∈ Icc a b) (ω : Ω) (f : UnitTorusDomain) :
    (δ/(r₀*Real.exp T)^2)*‖(f : UnitTorusL2)‖^2 ≤
      (⟪(f : UnitTorusL2),screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s) (U.operator ω) f⟫_ℂ).re := by
  let r (s : ℝ) := r₀*Real.exp s
  have hr (s : ℝ) : 0 < r s := mul_pos hr₀ (Real.exp_pos s)
  have hMon : Monotone r := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hGap := physicalScreeningGapAt_between hm (hr a) (hr s) hδ (hMon hs.1)
    ((pow_le_pow_left₀ (hr s).le (hMon hs.2) 2).trans hRatio) _ (hPost ω)
  have hδr : δ/(r T)^2 ≤ δ/(r s)^2 :=
    div_le_div_of_nonneg_left hδ.le (sq_pos_of_pos (hr s))
      (pow_le_pow_left₀ (hr s).le (hMon (hs.2.trans hbT)) 2)
  have hK {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (h : t=u) : screenedOperator m t hm ht (U.operator ω) =
      screenedOperator m u hm hu (U.operator ω) := by subst u; rfl
  have hτ : cutoffTime r₀ s = (r s)^2 := cutoffTime_eq_logRadius_sq r₀ s
  rw [hK (cutoffTime_pos hr₀ s) (pow_pos (hr s) 2) hτ]
  exact (mul_le_mul_of_nonneg_right hδr (sq_nonneg _)).trans (hGap f)

end FixedMass
