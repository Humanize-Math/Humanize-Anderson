import FixedMass.PhysicalTerminalContinuationClockPrefix
import FixedMass.PhysicalNonlinearPointSplit
import FixedMass.ContinuationMeanPrefixWeak

/-! An earlier cutoff in the actual geometric prefix inherits the
history, mean band and weak continuation bound at its own clock. -/

open Function MeasureTheory PAM4D Set

noncomputable section
namespace FixedMass

theorem physicalTerminalShootingClock_parameter_of_earlier_window
    {a S u v : ℝ} (ha : 1 < a) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ i)
    (hn : (n:ℝ)*Real.log a ≤ S) (hn' : S ≤ ((n+1:ℕ):ℝ)*Real.log a) (hu : u ∈ Icc (0:ℝ) 1) :
    let s := physicalTerminalShootingClock a S
    let T := s i+(s (i+1)-s i)*u
    (j:ℝ)*Real.log a ≤ v → v ≤ ((j+1:ℕ):ℝ)*Real.log a → v ≤ T →
    ∃ w ∈ Icc (0:ℝ) 1, v = s j+(s (j+1)-s j)*w ∧ (j=i → w ≤ u) := by
  intro s T hv hEnd hvT
  obtain ⟨_,_,hClock,_,_⟩ := physicalTerminalShootingClock_truncate ha hi hn hn' hu
  have hMon : Monotone s := physicalTerminalShootingClock_monotone ha.le
  have hStart : s j ≤ v := (hClock j hj).symm.le.trans hv
  have hStop : v ≤ s (j+1) := by
    by_cases h : j=i
    · subst j
      have hSpeed := sub_nonneg.mpr (hMon (Nat.le_succ i))
      exact hvT.trans ((add_le_add_left (mul_le_of_le_one_right hSpeed hu.2) _).trans_eq (by ring))
    · exact hEnd.trans_eq (hClock (j+1) (by omega))
  let Δ := s (j+1)-s j
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hMon (Nat.le_succ j))
  by_cases h : Δ=0
  · have hEq : s (j+1) = s j := sub_eq_zero.mp h
    exact ⟨0,⟨le_rfl,zero_le_one⟩,(le_antisymm (hStop.trans_eq hEq) hStart).trans (by simp),fun _ ↦ hu.1⟩
  · have hΔ₀ : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm h)
    let w := (v-s j)/Δ
    have hw : w ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hStart) hΔ, (div_le_one hΔ₀).2 (sub_le_sub_right hStop _)⟩
    have hV : v = s j+Δ*w := by
      dsimp only [w]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hΔ₀.ne']
      ring
    refine ⟨w,hw,hV,?_⟩
    intro hji
    apply (div_le_iff₀ hΔ₀).2
    change v-s j ≤ u*(s (j+1)-s j)
    rw [hji]
    change v ≤ s i+(s (i+1)-s i)*u at hvT
    linarith only [hvT]

theorem ContinuationData.earlier_history_mean_weak {d : ContinuationData}
    (hInitial : d.StrictRough (d.tailBefore 0 0))
    (hNext : ∀ i, d.tailBefore (i+1) 0 = d.tailDuringJump i 1)
    (hWeak : ∀ i, d.History i → d.Rough (d.tailBefore i 0) →
      ∀ v ∈ Icc (0:ℝ) 1, d.weakBefore i v)
    {i j : ℕ} (hj : j ≤ i) {u w : ℝ} (hw : w ≤ 1) (hwu : j=i → w ≤ u)
    (hHistory : d.History i) (hMean : d.MeanPrefix i u) :
    d.History j ∧ d.MeanPrefix j w ∧ ∀ v ∈ Icc (0:ℝ) w, d.weakBefore j v := by
  have hHist : d.History j := fun k hk ↦ hHistory k (hk.trans_le hj)
  refine ⟨hHist,?_,d.weak_prefix_of_history hInitial hNext hWeak hHist hw⟩
  by_cases h : j=i
  · subst j
    exact ContinuationData.meanPrefix_mono hMean (hwu rfl)
  · exact ContinuationData.meanPrefix_mono (ContinuationData.meanPrefix_earlier hMean (lt_of_le_of_ne hj h)) hw

theorem physicalNonlinearPointSplit_radius_mul_sqrt_two (r₀ u : ℝ) (hr₀ : 0 < r₀) :
    Real.exp u*r₀ = Real.sqrt 2*(Real.exp (physicalNonlinearPointSplitTime u)*r₀) := by
  let R := Real.exp u*r₀
  let b := Real.exp (physicalNonlinearPointSplitTime u)*r₀
  have hR : 0 < R := mul_pos (Real.exp_pos _) hr₀
  have hb : 0 < b := mul_pos (Real.exp_pos _) hr₀
  have hSq : b^2 = R^2/2 := by
    change (Real.exp (physicalNonlinearPointSplitTime u)*r₀)^2 = (Real.exp u*r₀)^2/2
    rw [← cutoffTime_eq_clockRadius_sq,← cutoffTime_eq_clockRadius_sq]
    exact cutoffTime_physicalNonlinearPointSplit r₀ u
  have hS : (Real.sqrt 2*b)^2 = R^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num),hSq]; ring
  have h := mul_nonneg (Real.sqrt_nonneg 2) hb.le
  exact le_antisymm ((sq_le_sq₀ hR.le h).mp hS.symm.le) ((sq_le_sq₀ h hR.le).mp hS.le)

end FixedMass
