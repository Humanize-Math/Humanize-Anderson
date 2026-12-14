import FixedMass.PhysicalTerminalScheduleGeometry
import FixedMass.PhysicalCumulantClock

/-! The shooting clock stops at the actual terminal radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

def physicalTerminalShootingClock (a S : ℝ) (j : ℕ) : ℝ :=
  min ((j : ℝ)*Real.log a) S

theorem physicalTerminalShootingClock_monotone {a S : ℝ} (ha : 1 ≤ a) :
    Monotone (physicalTerminalShootingClock a S) :=
  fun _ _ h ↦ min_le_min (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Real.log_nonneg ha)) le_rfl

theorem physicalTerminalShootingClock_eq_at_prefix {a S : ℝ} {n : ℕ}
    (ha : 1 ≤ a) (hn : (n : ℝ)*Real.log a ≤ S) {j : ℕ} (hj : j ≤ n) :
    physicalTerminalShootingClock a S j = (j : ℝ)*Real.log a :=
  min_eq_left ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (Real.log_nonneg ha)).trans hn)

theorem physicalTerminalShootingClock_eq_at_final {a S : ℝ} {n : ℕ}
    (hn : S ≤ ((n+1 : ℕ) : ℝ)*Real.log a) :
    physicalTerminalShootingClock a S (n+1) = S := min_eq_right hn

set_option maxHeartbeats 1300000 in
theorem eventually_physicalTerminalShootingClock_geometry (φ : UnitTorusMollifier) {c a α δ B : ℝ}
    (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hStep : a^2 ≤ 1+δ/2) :
    ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      let r (t : ℝ) := Real.exp t*r₀
      Monotone s ∧ s 0 = 0 ∧ s (n+1) = terminalPhysicalClock c ε ∧
      (∀ j ≤ n, s j = (j:ℝ)*Real.log a) ∧ r (s (n+1)) = rFinal ∧
      (∀ i : Fin n, r (s (i.val+1)) = (q i).radius) ∧
      (∀ i : Fin n, cutoffTime r₀ (s (i.val+1)) = (q i).radius^2) ∧
      (∀ j ≤ n, (r (s (j+1)))^2 ≤ (1+δ/2)*(r (s j))^2) := by
  filter_upwards [eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep] with ε hGeo
  intro hε r₀ rFinal h₀ n q s r
  obtain ⟨_,hr,_,_,_,_,_,_,_,hn,hn',_,_,_,_,hRatio,_⟩ := hGeo hε
  have hPrefix (j : ℕ) (hj : j ≤ n) : s j = (j:ℝ)*Real.log a :=
    physicalTerminalShootingClock_eq_at_prefix ha.le hn hj
  have hEnd : s (n+1) = terminalPhysicalClock c ε := physicalTerminalShootingClock_eq_at_final hn'.le
  have hRad (i : Fin n) : r (s (i.val+1)) = (q i).radius := by
    rw [hPrefix (i.val+1) i.isLt]
    dsimp only [r, q, geometricScreeningSteps]
    rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans ha),mul_comm]
    rfl
  refine ⟨physicalTerminalShootingClock_monotone ha.le,?_,hEnd,hPrefix,?_,hRad,?_,?_⟩
  · rw [hPrefix 0 (Nat.zero_le _)]
    simp only [Nat.cast_zero,zero_mul]
  · rw [hEnd]
    exact hr
  · intro i
    rw [cutoffTime_eq_clockRadius_sq r₀ (s (i.val+1))]
    exact congrArg (·^2) (hRad i)
  · intro j hj
    rw [hPrefix j hj]
    by_cases hjn : j=n
    · subst j
      rw [hEnd]
      have hh := hRatio n le_rfl
      change (r (if n=n then terminalPhysicalClock c ε else ((n+1:ℕ):ℝ)*Real.log a))^2 ≤
        (1+δ/2)*(r ((n:ℝ)*Real.log a))^2 at hh
      simpa only [if_pos rfl] using hh
    · rw [hPrefix (j+1) (by omega)]
      have hh := hRatio j hj
      change (r (if j=n then terminalPhysicalClock c ε else ((j+1:ℕ):ℝ)*Real.log a))^2 ≤
        (1+δ/2)*(r ((j:ℝ)*Real.log a))^2 at hh
      simpa only [if_neg hjn] using hh

end FixedMass
