import FixedMass.PhysicalNonlinearIntervalIdentity
import FixedMass.ScreeningPhysicalScaleGap

/-! All frozen intervals use the genuine simultaneous gap of the
marked geometric path. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScreeningOnSchedulePrefix_eq_take {Ω : Type*} [MeasurableSpace Ω] {n ℓ : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (h : ℓ ≤ n) :
    physicalScreeningOnSchedulePrefix m hm U q h =
      physicalScreeningPath m hm (U.reindex Prod.fst measurable_fst) ((screeningProductSteps (Ω := Ω) q).take ℓ) := by
  let f := screeningPrefixView (Ω := Ω) h
  have hf : Measurable f := measurable_screeningPrefixView h
  change (physicalScreeningOnProduct m hm U (q ∘ Fin.castLE h)).reindex f hf = _
  unfold physicalScreeningOnProduct
  rw [← physicalScreeningPath_reindex, List.map_ofFn]
  have hStep :
      List.ofFn (fun j : Fin ℓ ↦ (⟨q (Fin.castLE h j),fun p ↦ (f p).2 j,
        (measurable_pi_apply j).comp (measurable_snd.comp hf)⟩ : ScreeningStep (Ω × (Fin n → UnitTorusCandidate)))) =
      (screeningProductSteps (Ω := Ω) q).take ℓ := by
    apply List.ext_getElem (by simp [screeningProductSteps,List.length_take,Nat.min_eq_left h])
    intro j h₁ h₂
    simp only [screeningProductSteps,List.getElem_ofFn,List.getElem_take]
    rfl
  change physicalScreeningPath m hm (U.reindex Prod.fst measurable_fst)
    (List.ofFn (fun j : Fin ℓ ↦ (⟨q (Fin.castLE h j),fun p ↦ (f p).2 j,
      (measurable_pi_apply j).comp (measurable_snd.comp hf)⟩ : ScreeningStep (Ω × (Fin n → UnitTorusCandidate))))) = _
  rw [hStep]

theorem screeningRadius_log_time (r₀ : ℝ) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    r₀*Real.exp ((j:ℝ)*Real.log a) = screeningRadius r₀ a j := by
  rw [mul_comm (j:ℝ),← Real.rpow_def_of_pos ha,Real.rpow_natCast]
  rfl

set_option maxHeartbeats 1300000 in
theorem exists_physicalScreeningOnSchedulePrefix_simultaneous_gap {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδSmall : 3*δ ≤ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) {r₀ a rFinal : ℝ}
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a^2 ≤ 1+δ/2 → rFinal ≤ 1 → 2*Real.pi*rFinal ≤ 1 → B*rFinal ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ ω, physicalScreeningGapAt m hm hr (3*δ) (U.operator ω)) →
      let N := screeningCount r₀ a rFinal
      let q := geometricScreeningSteps (rFinal := rFinal) hr ha B δ
      ∀ᵐ p ∂physicalScreeningProductLaw P L q,
        (∀ (j : ℕ) (hj : j ≤ N), physicalScreeningGapAt m hm
          (screeningRadius_pos hr (zero_lt_one.trans ha) j) (3*δ)
          ((physicalScreeningOnSchedulePrefix m hm U q hj).operator p)) ∧
        ∀ (j : ℕ) (hj : j ≤ N) (v : ℝ),
          (j:ℝ)*Real.log a ≤ v → v ≤ ((j:ℝ)+1)*Real.log a →
          physicalScreeningGapAt m hm (mul_pos hr (Real.exp_pos v)) δ
            ((physicalScreeningOnSchedulePrefix m hm U q hj).operator p) := by
  obtain ⟨B,hB,hGap⟩ := exists_geometricPhysicalScreening_gap hm hδ hδSmall
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ L r₀ a rFinal hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U hInitial N q
  filter_upwards [physicalScreeningProductLaw_marks_mem P L q] with p hp
  let U' := U.pullback Prod.fst (measurable_fst : Measurable (Prod.fst : Ω × (Fin N → UnitTorusCandidate) → Ω))
  let c (i : Fin N) (p : Ω × (Fin N → UnitTorusCandidate)) := p.2 i
  have hc (i : Fin N) : Measurable (c i) := (measurable_pi_apply i).comp measurable_snd
  have hMarks (i : Fin N) (j : Fin (c i p).1) : ((c i p).2 j).2 ≤ 1 := (hp i j).2
  have hAll := hGap hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U' c hc p hMarks (hInitial p.1)
  have hPath (j : ℕ) (hj : j ≤ N) : physicalScreeningOnSchedulePrefix m hm U q hj =
      geometricPhysicalScreeningPath m hm hr ha B δ U' c hc j :=
    physicalScreeningOnSchedulePrefix_eq_take m hm U q hj
  constructor
  · intro j hj
    rw [hPath j hj]
    exact hAll.1 j hj
  · intro j hj v hv₀ hv₁
    rw [hPath j hj]
    have hPos := zero_lt_one.trans ha
    have hL : screeningRadius r₀ a j ≤ r₀*Real.exp v := by
      rw [← screeningRadius_log_time r₀ hPos j]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv₀) hr.le
    have hU : r₀*Real.exp v ≤ screeningRadius r₀ a (j+1) := by
      rw [← screeningRadius_log_time r₀ hPos (j+1),Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv₁) hr.le
    exact hAll.2.1 j hj (mul_pos hr (Real.exp_pos v)) hL hU

end FixedMass
