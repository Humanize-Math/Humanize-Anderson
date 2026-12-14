import FixedMass.PhysicalCoupledMarksValid
import FixedMass.ScreeningPhysicalScaleGap

/-! The deterministic geometric entry gap for every valid finite
prefix, as used in the fixed-centre phase contour. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

namespace FixedMass
noncomputable section

local instance physicalCoupledMarkedPrefixGap_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_geometricScreeningLocationMarked_prefix_gap_between_width_ge {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδSmall : 3*δ ≤ 2) :
    ∃ B₀ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal B : ℝ}
      (hBwidth : B₀ ≤ B)
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a^2 ≤ 1+δ/2 → rFinal ≤ 1 → 2*Real.pi*rFinal ≤ 1 → B*rFinal ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) →
      ∀ (ss : List ScreeningLocationStage)
        (hN : ss.length ≤ screeningCount r₀ a rFinal) (u : ScreeningLocationMarks ss),
      screeningLocationAllMarksInUnitInterval ss u →
      (∀ i : Fin ss.length, (ss.get i).radius = geometricScreeningSteps hr ha B δ (Fin.castLE hN i)) →
      ∀ {ρ : ℝ} (hρ : 0 < ρ),
      screeningRadius r₀ a ss.length ≤ ρ → ρ ≤ screeningRadius r₀ a (ss.length+1) →
      physicalScreeningGapAt m hm hρ δ
        ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator ω) := by
  obtain ⟨B₀,hB₀,hGeom⟩ := exists_geometricPhysicalScreening_gap_width_ge hm hδ hδSmall
  refine ⟨B₀,hB₀,?_⟩
  intro Ω _ r₀ a rFinal B hB hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U ω hInit ss hN u hU hRadius ρ hρ hLo hHi
  let N := screeningCount r₀ a rFinal
  let q := geometricScreeningSteps (rFinal := rFinal) hr ha B δ
  let c (i : Fin N) (_ : Ω) : UnitTorusCandidate :=
    if h : i.val < ss.length then
      (ss.get ⟨i.val,h⟩).marked (screeningLocationMarksAt ss u ⟨i.val,h⟩)
    else ⟨0,Fin.elim0⟩
  have hc (i : Fin N) : Measurable (c i) := measurable_const
  have hValid (i : Fin N) (j : Fin (c i ω).1) : ((c i ω).2 j).2 ≤ 1 := by
    by_cases h : i.val < ss.length
    · revert j
      rw [show c i ω = (ss.get ⟨i.val,h⟩).marked (screeningLocationMarksAt ss u ⟨i.val,h⟩) from dif_pos h]
      exact fun j ↦ (screeningLocationMarksAt_mem_unitInterval ss u hU ⟨i.val,h⟩ j).2
    · have hEq : (c i ω).1 = 0 := by simp [c,h]
      exact Fin.elim0 (Fin.cast hEq j)
  let S := geometricPhysicalScreeningPath m hm hr ha B δ U c hc
  have hSteps : (screeningLocationMarkedSteps ss u : List (ScreeningStep Ω)) =
      (List.ofFn fun i : Fin N ↦ (⟨q i,c i,hc i⟩ : ScreeningStep Ω)).take ss.length := by
    rw [screeningLocationMarkedSteps_eq_ofFn]
    apply List.ext_getElem (by simp [List.length_take,Nat.min_eq_left hN,N])
    intro j h₁ h₂
    simp only [List.getElem_ofFn,List.getElem_take]
    have hj : j < ss.length := by simpa only [List.length_ofFn] using h₁
    have hR : (ss.get ⟨j,hj⟩).radius = q ⟨j,hj.trans_le hN⟩ := hRadius ⟨j,hj⟩
    simp only [c,dif_pos hj,hR]
  have hGap := (hGeom hB hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U c hc ω hValid hInit).2.1
    ss.length hN hρ hLo hHi
  change physicalScreeningGapAt m hm _ δ ((S ss.length).operator ω) at hGap
  rw [hSteps]
  exact hGap

set_option maxHeartbeats 1300000 in
theorem exists_geometricScreeningLocationMarked_prefix_gap_between {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδSmall : 3*δ ≤ 2) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal : ℝ}
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a^2 ≤ 1+δ/2 → rFinal ≤ 1 → 2*Real.pi*rFinal ≤ 1 → B*rFinal ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) →
      ∀ (ss : List ScreeningLocationStage)
        (hN : ss.length ≤ screeningCount r₀ a rFinal) (u : ScreeningLocationMarks ss),
      screeningLocationAllMarksInUnitInterval ss u →
      (∀ i : Fin ss.length, (ss.get i).radius = geometricScreeningSteps hr ha B δ (Fin.castLE hN i)) →
      ∀ {ρ : ℝ} (hρ : 0 < ρ),
      screeningRadius r₀ a ss.length ≤ ρ → ρ ≤ screeningRadius r₀ a (ss.length+1) →
      physicalScreeningGapAt m hm hρ δ
        ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator ω) := by
  obtain ⟨B,hB,h⟩ := exists_geometricScreeningLocationMarked_prefix_gap_between_width_ge hm hδ hδSmall
  refine ⟨B,hB,?_⟩
  intro Ω _ r₀ a rFinal hr ha hFinal
  exact h (B := B) le_rfl hr ha hFinal

theorem exists_geometricScreeningLocationMarked_prefix_gap {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδSmall : 3*δ ≤ 2) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal : ℝ}
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a^2 ≤ 1+δ/2 → rFinal ≤ 1 → 2*Real.pi*rFinal ≤ 1 → B*rFinal ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) →
      ∀ (ss : List ScreeningLocationStage)
        (hN : ss.length ≤ screeningCount r₀ a rFinal) (u : ScreeningLocationMarks ss),
      screeningLocationAllMarksInUnitInterval ss u →
      (∀ i : Fin ss.length, (ss.get i).radius = geometricScreeningSteps hr ha B δ (Fin.castLE hN i)) →
      physicalScreeningGapAt m hm (screeningRadius_pos hr (zero_lt_one.trans ha) ss.length) δ
        ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator ω) := by
  obtain ⟨B,hB,hGeom⟩ := exists_geometricScreeningLocationMarked_prefix_gap_between hm hδ hδSmall
  refine ⟨B,hB,?_⟩
  intro Ω _ r₀ a rFinal hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U ω hInit ss hN u hU hRadius
  have hStep : screeningRadius r₀ a ss.length ≤ screeningRadius r₀ a (ss.length+1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (Nat.le_succ _)) hr.le
  exact hGeom hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U ω hInit ss hN u hU hRadius
    (screeningRadius_pos hr (zero_lt_one.trans ha) ss.length) le_rfl hStep

end
end FixedMass
