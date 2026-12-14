import FixedMass.OrdinaryCumulantFlow

/-! Exact primitive of the ordinary and marked cutoff-flow insertions on
a closed interval on which the screening potential is held fixed. -/

open MeasureTheory PAM4D Set

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem continuousOn_cutoffHeatLog {m r₀ a b : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) :
    ContinuousOn (cutoffHeatLog m hr₀) (Icc a b) := by
  let t := cutoffTime r₀
  have ht : Continuous t := continuous_iff_continuousAt.2 (fun s ↦ (hasDerivAt_cutoffTime r₀ s).continuousAt)
  have hMono : Monotone t := fun u v huv ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv (by norm_num))) (sq_nonneg _)
  have hH : ContinuousOn (massiveHeatPath m ∘ t) (Icc a b) :=
    (continuousOn_massiveHeatPath hm (cutoffTime_pos hr₀ a)).comp ht.continuousOn (fun s hs ↦ hMono hs.1)
  have h : ContinuousOn (fun s ↦ (2*t s) • (massiveHeatPath m ∘ t) s) (Icc a b) :=
    ((continuous_const.mul ht).continuousOn.smul hH)
  refine h.congr (fun s hs ↦ ?_)
  dsimp only [cutoffHeatLog,Function.comp_apply,t]
  rw [massiveHeatPath_of_pos (cutoffTime_pos hr₀ s)]

theorem effective_potential_log_sub_eq_integral {m r₀ a b : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀)
    (hab : a ≤ b) (U : UnitTorusOperator)
    (hUnit : ∀ s ∈ Icc a b, IsUnit (1-U*cutoffGreenLog m hm r₀ s)) :
    let V (s : ℝ) := effectivePotential (cutoffGreenLog m hm r₀ s) U
    V b-V a = ∫ s in a..b, V s*cutoffHeatLog m hr₀ s*V s := by
  intro V
  have hDeriv (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt V (V s*cutoffHeatLog m hr₀ s*V s) s :=
    effective_potential_log_derivative hm hr₀ (hUnit s hs)
  have hV : ContinuousOn V (Icc a b) := fun s hs ↦ (hDeriv s hs).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun s ↦ V s*cutoffHeatLog m hr₀ s*V s) (Icc a b) :=
    (hV.mul (continuousOn_cutoffHeatLog hm hr₀)).mul hV
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hD.intervalIntegrable_of_Icc hab)
  rw [uIcc_of_le hab]
  exact hDeriv

theorem effective_marked_log_sub_eq_integral {m r₀ a b : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀)
    (hab : a ≤ b) (U : UnitTorusOperator)
    (hUnit : ∀ s ∈ Icc a b, IsUnit (1-U*cutoffGreenLog m hm r₀ s)) :
    let V (s : ℝ) := effectivePotential (cutoffGreenLog m hm r₀ s) U
    let J (s : ℝ) := effectiveMarked (cutoffGreenLog m hm r₀ s) U
    J b-J a = ∫ s in a..b, J s*cutoffHeatLog m hr₀ s*V s+V s*cutoffHeatLog m hr₀ s*J s := by
  intro V J
  have hDeriv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt J (J s*cutoffHeatLog m hr₀ s*V s+V s*cutoffHeatLog m hr₀ s*J s) s :=
    effective_marked_log_derivative hm hr₀ (hUnit s hs)
  have hV : ContinuousOn V (Icc a b) := fun s hs ↦
    (effective_potential_log_derivative hm hr₀ (hUnit s hs)).continuousAt.continuousWithinAt
  have hJ : ContinuousOn J (Icc a b) := fun s hs ↦ (hDeriv s hs).continuousAt.continuousWithinAt
  have hH : ContinuousOn (cutoffHeatLog m hr₀) (Icc a b) := continuousOn_cutoffHeatLog hm hr₀
  have hD : ContinuousOn (fun s ↦ J s*cutoffHeatLog m hr₀ s*V s+V s*cutoffHeatLog m hr₀ s*J s) (Icc a b) :=
    ((hJ.mul hH).mul hV).add ((hV.mul hH).mul hJ)
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hD.intervalIntegrable_of_Icc hab)
  rw [uIcc_of_le hab]
  exact hDeriv

end FixedMass
