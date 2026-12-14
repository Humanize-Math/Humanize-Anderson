import FixedMass.PhysicalNonlinearPrefix

/-! Exact increments and the pointwise order of the physical schedule,
for the original common sample. -/

open Function MeasureTheory PAM4D
open scoped FixedMass

noncomputable section
namespace FixedMass

theorem physicalScreeningOnSchedulePrefix_sub_eq_lastJump {Ω : Type*} [MeasurableSpace Ω] {S : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    (q : Fin S → ScreeningRadius) (i : Fin S) (p : Ω × (Fin S → UnitTorusCandidate)) :
    (physicalScreeningOnSchedulePrefix m hm U q (Nat.le_of_lt i.isLt)).operator p -
      (physicalScreeningOnSchedulePrefix m hm U q i.isLt).operator p =
        (physicalScreeningLastJumpSection m hm U (q ∘ Fin.castLE i.isLt)).operator
          (screeningPrefixView i.isLt p) := by
  rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningOnSchedulePrefix_operator,
    physicalScreeningPrefixOperator_pre,physicalScreeningPrefixOperator_post]
  exact physicalScreeningPrefixSection_operator_sub_final m hm U _ _

theorem physicalScreeningOnSchedulePrefix_value_eq_pre_sub_lastJump {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ} (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    (q : Fin S → ScreeningRadius) (i : Fin S) (p : Ω × (Fin S → UnitTorusCandidate)) (x : UnitTorus) :
    (physicalScreeningOnSchedulePrefix m hm U q i.isLt).value (p,x) =
      (physicalScreeningOnSchedulePrefix m hm U q (Nat.le_of_lt i.isLt)).value (p,x) -
        physicalScreeningLastJump m hm U (q ∘ Fin.castLE i.isLt) (screeningPrefixView i.isLt p) x := by
  exact physicalScreeningOnProduct_value_eq_prefix_sub_lastJump m hm U _ _ x

theorem physicalScreeningOnSchedulePrefix_value_antitone {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ} (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin S → ScreeningRadius)
    {k s : ℕ} (hks : k ≤ s) (hs : s ≤ S) (p : Ω × (Fin S → UnitTorusCandidate)) (x : UnitTorus) :
    (physicalScreeningOnSchedulePrefix m hm U q hs).value (p,x) ≤
      (physicalScreeningOnSchedulePrefix m hm U q (hks.trans hs)).value (p,x) := by
  induction s, hks using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    let i : Fin S := ⟨j,hs⟩
    have h := physicalScreeningOnSchedulePrefix_value_eq_pre_sub_lastJump m hm U q i p x
    have hz : 0 ≤ physicalScreeningLastJump m hm U (q ∘ Fin.castLE i.isLt) (screeningPrefixView i.isLt p) x := by
      unfold physicalScreeningLastJump
      exact addScreeningPotential_nonneg _ _ _ _ _ _ _
    have h' : (physicalScreeningOnSchedulePrefix m hm U q hs).value (p,x) ≤
        (physicalScreeningOnSchedulePrefix m hm U q (Nat.le_of_lt i.isLt)).value (p,x) :=
      h.trans_le (sub_le_self _ hz)
    exact h'.trans (ih (Nat.le_of_lt i.isLt))

end FixedMass
