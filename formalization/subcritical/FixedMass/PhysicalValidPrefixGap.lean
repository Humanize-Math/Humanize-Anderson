import FixedMass.PhysicalNonlinearPathGap
import FixedMass.PhysicalCumulantValidMarks

/-! The geometric entry gap for every sample of the valid-mark
representative, with prefix laws unchanged. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalValidPrefixGapUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem screeningPrefixView_surjective {Ω : Type*} {n j : ℕ} (hj : j ≤ n) :
    Surjective (screeningPrefixView (Ω := Ω) hj) := by
  intro p
  let c (i : Fin n) : UnitTorusCandidate :=
    if h : i.val < j then p.2 ⟨i.val,h⟩ else ⟨0,Fin.elim0⟩
  refine ⟨(p.1,c),Prod.ext rfl (funext fun i ↦ ?_)⟩
  change c (Fin.castLE hj i) = p.2 i
  change (if h : i.val < j then p.2 ⟨i.val,h⟩ else ⟨0,Fin.elim0⟩) = p.2 i
  rw [dif_pos i.isLt]

private theorem validScreeningSample_prefixView {Ω : Type*} {n j : ℕ} (hj : j ≤ n)
    (p : Ω × (Fin n → UnitTorusCandidate)) :
    validScreeningSample (screeningPrefixView hj p) = screeningPrefixView hj (validScreeningSample p) := rfl

set_option maxHeartbeats 1500000 in
theorem exists_physicalScreeningValidPrefix_entry_gap_width_ge {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδSmall : 3*δ ≤ 2) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal B : ℝ}
      (hBwidth : B₀ ≤ B)
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a^2 ≤ 1+δ/2 → rFinal ≤ 1 → 2*Real.pi*rFinal ≤ 1 → B*rFinal ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ ω, physicalScreeningGapAt m hm hr (3*δ) (U.operator ω)) →
      let N := screeningCount r₀ a rFinal
      let q := geometricScreeningSteps (rFinal := rFinal) hr ha B δ
      ∀ (j : ℕ) (hj : j ≤ N) (p : Ω × (Fin j → UnitTorusCandidate)),
        physicalScreeningGapAt m hm (screeningRadius_pos hr (zero_lt_one.trans ha) j) (3*δ)
          ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hj)).operator p) := by
  obtain ⟨B₀,hB₀,h⟩ := exists_geometricPhysicalScreening_gap_width_ge hm hδ hδSmall
  refine ⟨B₀,hB₀,?_⟩
  intro Ω _ r₀ a rFinal B hBwidth hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U hInitial N q j hj p
  obtain ⟨p',hp'⟩ := screeningPrefixView_surjective hj p
  let v := validScreeningSample p'
  let U₀ := U.pullback Prod.fst (measurable_fst : Measurable (Prod.fst : Ω × (Fin N → UnitTorusCandidate) → Ω))
  let c (i : Fin N) (p : Ω × (Fin N → UnitTorusCandidate)) := p.2 i
  have hc (i : Fin N) : Measurable (c i) := (measurable_pi_apply i).comp measurable_snd
  have hMarks (i : Fin N) (l : Fin (c i v).1) : ((c i v).2 l).2 ≤ 1 :=
    (validMarkedCandidates_mark_mem (p'.2 i) l).2
  have hAll := h hBwidth hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U₀ c hc v hMarks (hInitial v.1)
  have hPath : physicalScreeningOnSchedulePrefix m hm U q hj =
      geometricPhysicalScreeningPath m hm hr ha B δ U₀ c hc j :=
    physicalScreeningOnSchedulePrefix_eq_take m hm U q hj
  have hh := hAll.1 j hj
  rw [← hPath] at hh
  have he : (physicalScreeningOnSchedulePrefix m hm U q hj).operator v =
      (physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hj)).operator p := by
    rw [physicalScreeningValidOnProduct_operator]
    change (physicalScreeningOnProduct m hm U (q ∘ Fin.castLE hj)).operator (screeningPrefixView hj v) = _
    rw [← validScreeningSample_prefixView hj p',hp']
  rwa [he] at hh

theorem exists_physicalScreeningValidPrefix_entry_gap {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδSmall : 3*δ ≤ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal : ℝ}
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a^2 ≤ 1+δ/2 → rFinal ≤ 1 → 2*Real.pi*rFinal ≤ 1 → B*rFinal ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ ω, physicalScreeningGapAt m hm hr (3*δ) (U.operator ω)) →
      let N := screeningCount r₀ a rFinal
      let q := geometricScreeningSteps (rFinal := rFinal) hr ha B δ
      ∀ (j : ℕ) (hj : j ≤ N) (p : Ω × (Fin j → UnitTorusCandidate)),
        physicalScreeningGapAt m hm (screeningRadius_pos hr (zero_lt_one.trans ha) j) (3*δ)
          ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hj)).operator p) := by
  obtain ⟨B,hB,h⟩ := exists_physicalScreeningValidPrefix_entry_gap_width_ge hm hδ hδSmall
  refine ⟨B,hB,?_⟩
  intro Ω _ r₀ a rFinal hr ha hFinal
  exact h (B := B) le_rfl hr ha hFinal

end FixedMass

