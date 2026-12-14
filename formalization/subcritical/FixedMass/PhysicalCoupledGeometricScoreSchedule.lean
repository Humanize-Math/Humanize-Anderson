import FixedMass.PhysicalCoupledGeometricScore
import FixedMass.PhysicalCandidateScheduleBound

/-! The geometric count obtained from the finite histories equals the
physical schedule count with its checked Bernstein tail. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

namespace FixedMass
noncomputable section

local instance physicalCoupledGeometricScoreSchedule_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalScheduleRareCandidateCount_succ
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (r : ℝ) (E : Set UnitTorus) (p : Ω × (Fin (n+1) → UnitTorusCandidate)) :
    physicalScheduleRareCandidateCount m hm U q r E p =
      physicalScheduleRareCandidateCount m hm U (q ∘ Fin.castSucc) r E (screeningLastView p).1 +
        ((q (Fin.last n)).radius/r)^2*physicalLastRareCandidateCount m hm U q E p := by
  unfold physicalScheduleRareCandidateCount
  rw [Fin.sum_univ_castSucc]
  rfl

set_option maxHeartbeats 1700000 in
theorem physicalGeometricRareCountPath_product_eq_scheduleCount
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (r : ℝ) (E : Set UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate)) :
    physicalGeometricRareCountPath m hm r p E (screeningProductSteps q) (U.reindex Prod.fst measurable_fst) =
      physicalScheduleRareCandidateCount m hm U q r E p := by
  induction n with
  | zero =>
      simp [physicalGeometricRareCountPath,physicalScheduleRareCandidateCount,screeningProductSteps]
  | succ n ih =>
      let ψ : Ω × (Fin (n+1) → UnitTorusCandidate) → Ω × (Fin n → UnitTorusCandidate) :=
        Prod.fst ∘ screeningLastView
      have hψ : Measurable ψ := measurable_fst.comp measurable_screeningLastView
      let s (i : Fin (n+1)) : ScreeningStep (Ω × (Fin (n+1) → UnitTorusCandidate)) :=
        ⟨q i,fun p ↦ p.2 i,(measurable_pi_apply i).comp measurable_snd⟩
      have hS : List.ofFn (fun i ↦ s i.castSucc) =
          (screeningProductSteps (q ∘ Fin.castSucc)).map (fun r ↦ r.reindex ψ hψ) := by
        rw [screeningProductSteps,List.map_ofFn]
        rfl
      change physicalGeometricRareCountPath m hm r p E (List.ofFn s) (U.reindex Prod.fst measurable_fst) = _
      rw [List.ofFn_succ',List.concat_eq_append,physicalGeometricRareCountPath_append,hS]
      have hU : U.reindex Prod.fst measurable_fst = (U.reindex Prod.fst measurable_fst).reindex ψ hψ := by
        apply ScreeningPotentialSection.ext_value_bound <;> rfl
      conv_lhs => rw [hU]
      rw [physicalGeometricRareCountPath_reindex,physicalScreeningPath_reindex,physicalGeometricRareCountPath,
        physicalGeometricRareCountPath,add_zero,ih,physicalScheduleRareCandidateCount_succ]
      rfl

end
end FixedMass
