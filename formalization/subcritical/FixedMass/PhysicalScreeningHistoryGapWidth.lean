import FixedMass.PhysicalScreeningHistoryGap
import FixedMass.ScreeningPhysicalScaleGap

/-! Geometry of the positive-weight histories in the conditional experiment. -/

open Function MeasureTheory PAM4D Set

namespace FixedMass
noncomputable section

set_option maxHeartbeats 850000 in
/-- The deterministic geometric gap applies to every positive-weight
history. The forced marks used to freeze decisions are replaced by
valid endpoint marks producing exactly the same operator. -/
theorem exists_geometricScreeningLocationHistory_terminal_gap_width_ge {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδSmall : 3 * δ ≤ 2) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal B : ℝ}
      (hBwidth : B₀ ≤ B)
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a ^ 2 ≤ 1 + δ / 2 → rFinal ≤ 1 → 2 * Real.pi * rFinal ≤ 1 → B * rFinal ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr (3 * δ) (U.operator ω) →
      ∀ (ss : List ScreeningLocationStage) (hN : ss.length = screeningCount r₀ a rFinal),
      (∀ i : Fin ss.length, (ss.get i).radius = geometricScreeningSteps hr ha B δ (Fin.cast hN i)) →
      ∀ b : ScreeningLocationHistory ss,
      screeningLocationHistoryWeight m hm ω ss U b ≠ 0 →
      physicalScreeningGapAt m hm (hr.trans_le hFinal) δ
        ((physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)).operator ω) := by
  obtain ⟨B₀, hB₀, hGeom⟩ := exists_geometricPhysicalScreening_gap_width_ge hm hδ hδSmall
  refine ⟨B₀, hB₀, ?_⟩
  intro Ω _ r₀ a rFinal B hBwidth hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U ω hInit ss hN hRad b hb
  let N := screeningCount r₀ a rFinal
  let u := screeningLocationEndpointMarks ss b
  let q := geometricScreeningSteps (rFinal := rFinal) hr ha B δ
  let c (i : Fin N) (_ : Ω) : UnitTorusCandidate :=
    (ss.get (Fin.cast hN.symm i)).marked (screeningLocationMarksAt ss u (Fin.cast hN.symm i))
  have hc : ∀ i, Measurable (c i) := fun _ ↦ measurable_const
  have hValid : ∀ i j, ((c i ω).2 j).2 ≤ 1 := fun i j ↦
    (screeningLocationMarksAt_mem_unitInterval ss u (screeningLocationEndpointMarks_in_unitInterval ss b)
      (Fin.cast hN.symm i) j).2
  have hSteps : (screeningLocationMarkedSteps ss u : List (ScreeningStep Ω)) =
      List.ofFn (fun i : Fin N ↦ ⟨q i, c i, hc i⟩) := by
    rw [screeningLocationMarkedSteps_eq_ofFn]
    apply List.ext_getElem (by simpa only [List.length_ofFn] using hN)
    intro j h₁ h₂
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hR : (ss.get ⟨j, by simpa only [List.length_ofFn] using h₁⟩).radius = q ⟨j, by
        simpa only [List.length_ofFn] using h₂⟩ := hRad _
    change (⟨(ss.get ⟨j, _⟩).radius, fun _ ↦ (ss.get ⟨j, _⟩).marked (screeningLocationMarksAt ss u ⟨j, _⟩),
        measurable_const⟩ : ScreeningStep Ω) = ⟨q ⟨j, _⟩, c ⟨j, _⟩, _⟩
    rw [hR]
    rfl
  have hTerm := (hGeom hBwidth hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U c hc ω hValid hInit).2.1 N le_rfl
    (hr.trans_le hFinal) (screeningCount_brackets hr ha hFinal).1 (screeningCount_brackets hr ha hFinal).2.le
  change physicalScreeningGapAt m hm (hr.trans_le hFinal) δ
    ((geometricPhysicalScreeningPath m hm hr ha B δ U c hc N).operator ω) at hTerm
  unfold geometricPhysicalScreeningPath at hTerm
  rw [List.take_of_length_le (by rw [List.length_ofFn]), ← hSteps] at hTerm
  rw [screeningLocationHistory_operator_eq_endpointMarks_of_posWeight m hm ω ss U b hb]
  exact hTerm

end
end FixedMass

