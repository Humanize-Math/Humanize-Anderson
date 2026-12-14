import FixedMass.PhysicalTerminalSupply

/-! Deterministic total localization reach and stage count for the
manuscript terminal geometric schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem eventually_terminal_geometric_reach_count
    (φ : UnitTorusMollifier) {a d B δ : ℝ} (ha : 1 < a) (hd : 0 < d) (hB : 0 ≤ B) :
    ∀ᶠ ε in cutoffFilter,
      let r := terminalPhysicalRadius ε
      let r₀ := terminalMicroscopicRadius d ε
      let q := geometricScreeningSteps (rFinal := r) (terminalMicroscopicRadius_pos hd ε) ha B δ
      screeningScheduleInputReach q + ε * φ.radius ≤
        ((5/2)*B*(a/(a-1)) + φ.radius/d)*r ∧
      (screeningCount r₀ a r : ℝ) ≤ (2/Real.log a) * logCutoff ε := by
  have hL := tendsto_logCutoff_atTop.eventually_ge_atTop (-Real.log d)
  filter_upwards [hL,eventually_terminalMicroscopicRadius_le d,self_mem_nhdsWithin] with ε hL' hFine hε
  intro r r₀ q
  change 0 < ε at hε
  have hr₀eq : r₀ = d*ε := by simp [r₀,terminalMicroscopicRadius,hε]
  have hr₀ : 0 < r₀ := terminalMicroscopicRadius_pos hd ε
  have hr : 0 < r := terminalPhysicalRadius_pos ε
  have hReach := geometricScreeningSteps_inputReach_le hr₀ ha hFine hB δ
  have hDil : ε*φ.radius ≤ (φ.radius/d)*r := by
    have h := mul_le_mul_of_nonneg_right hFine (div_nonneg φ.radius_nonneg hd.le)
    change r₀ * (φ.radius/d) ≤ r * (φ.radius/d) at h
    rw [hr₀eq] at h
    calc
      _ = (d*ε)*(φ.radius/d) := by field_simp [hd.ne']; ring
      _ ≤ _ := h
      _ = _ := mul_comm _ _
  refine ⟨(add_le_add hReach hDil).trans_eq (by ring),?_⟩
  have hLog : Real.log (r/r₀) ≤ 2*logCutoff ε := by
    have hOne := terminalPhysicalRadius_le_one ε
    calc
      _ ≤ Real.log (1/r₀) := (Real.log_le_log_iff (div_pos hr hr₀) (div_pos one_pos hr₀)).2
        (div_le_div_of_nonneg_right hOne hr₀.le)
      _ = logCutoff ε-Real.log d := by
        rw [hr₀eq,Real.log_div one_ne_zero (mul_ne_zero hd.ne' hε.ne'),Real.log_one,
          Real.log_mul hd.ne' hε.ne',logCutoff,one_div,Real.log_inv]
        ring
      _ ≤ _ := by linarith only [hL']
  exact (screeningCount_le_logCost hr₀ ha hFine hLog).trans_eq (by ring)

end FixedMass
