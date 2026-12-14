import FixedMass.PhysicalScreeningHistoryGapWidth
import FixedMass.PhysicalTerminalSupply
import FixedMass.PhysicalScreeningHistoryGaussian
import FixedMass.PhysicalScreeningHistoryConditioning

/-! Every supported history of the geometric terminal experiment has
the gap used in the marked Gaussian response comparison. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

namespace FixedMass
noncomputable section

set_option maxHeartbeats 1500000 in
theorem exists_eventually_geometricTerminal_supportedHistory_gap_width_ge
    {m δ a : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) :
    ∃ B₀ > 0, ∀ {B D c strength : ℝ} (hD₀ : 0 ≤ D) (hc : 0 < c),
      B₀ ≤ B → D*c^2 ≤ 1/8 → ∀ counterterm : ℝ → ℝ,
      (∀ᶠ ε in cutoffFilter, |counterterm ε| * (c*ε)^2 ≤ 1/8) →
      ∀ᶠ ε in cutoffFilter,
      let r := terminalPhysicalRadius ε
      let N := screeningCount (terminalMicroscopicRadius c ε) a r
      let q := geometricScreeningSteps (rFinal := r) (terminalMicroscopicRadius_pos hc ε) ha B δ
      ∀ (k : Fin N → ℕ) (x : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ)),
      let ss := screeningLocationStagesAtCounts q k x
      let U := constantGaussianScreeningInitial hD₀ strength ε (counterterm ε) noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ ((A b).operator t) := by
  have hδGap : 3*δ ≤ 2 := by linarith
  obtain ⟨B₀,hB₀,hGeom⟩ := exists_geometricScreeningLocationHistory_terminal_gap_width_ge hm hδ hδGap
  refine ⟨B₀,hB₀,?_⟩
  intro B D c strength hD₀ hc hB hLocal counterterm hC
  have hWidth' (b : ℝ) : ∀ᶠ ε in cutoffFilter, b*terminalPhysicalRadius ε ≤ 1 := by
    have h := tendsto_terminalPhysicalRadius_zero.const_mul b
    exact (h.eventually (Iio_mem_nhds (show b*0 < 1 by simp))).mono fun _ he ↦ he.le
  filter_upwards [hC,eventually_terminalMicroscopicRadius_le c,hWidth' (2*Real.pi),
    hWidth' B,self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with ε hCε hFine hSmall hWidth hε
  intro r N q k x noise ss U A b t hb
  change 0 < ε at hε
  have hInit : physicalScreeningGapAt m hm (terminalMicroscopicRadius_pos hc ε) (3*δ) (U.operator t) := by
    have h := physicalScreeningGapAt_of_initial_clamp (strength := strength) hm hD₀ hε hc hδSmall hLocal hCε
      (noise + (t : ℂ) • (1 : C(UnitTorus, ℂ)))
    simp only [physicalScreeningGapAt,terminalMicroscopicRadius,if_pos hε] at ⊢ h
    dsimp only [U,constantGaussianScreeningInitial]
    rw [clampedScreeningInitial_operator_eq]
    exact h
  have hN : ss.length = N := screeningLocationStagesAtCounts_length q k x
  have hRad (i : Fin ss.length) : (ss.get i).radius = q (Fin.cast hN i) := by
    have h := screeningLocationStagesAtCounts_get q k x (Fin.cast hN i)
    change ss.get (Fin.cast hN.symm (Fin.cast hN i)) = _ at h
    have hCast : Fin.cast hN.symm (Fin.cast hN i) = i := Fin.ext rfl
    rw [hCast] at h
    exact congrArg ScreeningLocationStage.radius h
  exact hGeom hB (terminalMicroscopicRadius_pos hc ε) ha hFine haδ (terminalPhysicalRadius_le_one ε)
    hSmall hWidth U t hInit ss hN hRad b hb

end
end FixedMass
