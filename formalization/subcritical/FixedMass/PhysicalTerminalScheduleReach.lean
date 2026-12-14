import FixedMass.PhysicalTerminalScheduleGeometry

/-! The locality radius bound includes the empty prefix and uses
the entry radius of the actual stage. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem eventually_physicalTerminalSchedule_prefix_reach (φ : UnitTorusMollifier)
    {c a α δ B : ℝ} (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hStep : a^2 ≤ 1+δ/2) :
    ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let Q := physicalScreeningPrefixes q ⟨r₀,h₀,B*r₀,δ⟩
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let r (s : ℝ) := Real.exp s*r₀
      let G := (5/2)*B*(a/(a-1))+φ.radius/c
      0 ≤ G ∧ ∀ j ≤ n, screeningScheduleInputReach (Q j)+ε*φ.radius ≤ G*r (t j) := by
  filter_upwards [eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep] with ε h
  intro hε r₀ rFinal h₀ n q Q t r G
  obtain ⟨_,_,_,_,_,_,_,_,hZero,_,_,_,_,_,hRad,_,hReach⟩ := h hε
  have hG₀ : 0 ≤ (5/2)*B*(a/(a-1)) :=
    mul_nonneg (mul_nonneg (by norm_num) hB) (div_nonneg (zero_lt_one.trans ha).le (sub_nonneg.mpr ha.le))
  have hG₁ : 0 ≤ φ.radius/c := div_nonneg φ.radius_nonneg hc.le
  refine ⟨add_nonneg hG₀ hG₁,?_⟩
  intro j hj
  cases j with
  | zero =>
    have hR : r (t 0) = r₀ := by
      change t 0 = 0 at hZero
      rw [hZero]
      simp only [r,Real.exp_zero,one_mul]
    rw [hR,show screeningScheduleInputReach (Q 0) = 0 by simp [screeningScheduleInputReach],zero_add]
    have h : (φ.radius/c)*r₀ ≤ G*r₀ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hG₀) h₀.le
    exact (by dsimp only [r₀]; field_simp [hc.ne']; ring : ε*φ.radius = (φ.radius/c)*r₀).le.trans h
  | succ i =>
    have h := (hReach i hj).2.2.2.2.2
    have hLast := hRad i hj
    change (Q (i+1) (Fin.last i)).radius = r (t (i+1)) at hLast
    change screeningScheduleInputReach (Q (i+1))+ε*φ.radius ≤ G*(Q (i+1) (Fin.last i)).radius at h
    rwa [hLast] at h

end FixedMass
