import FixedMass.PhysicalCandidateOnlyPhase
import FixedMass.PhysicalScreeningHistory

/-! On the actual real inputs, replacing current marks by the realized
Boolean decisions gives exactly the candidate-only operator. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCandidateOnlyRealized_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalCandidateOnlyScreening_operator_eq_realized
    {Ω : Type*} [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m)
    (s : ScreeningLocationStage) (U V : ScreeningPotentialSection Ω) (p : Ω)
    (u : Fin s.count → ℝ) (hV : ∀ x : UnitTorus, U.value (p,x) = V.value (p,x)) :
    let b := s.activePattern m hm V p u
    (physicalCandidateOnlyScreening m hm s.radius U).operator (p,s.marked u) =
      (physicalCandidateOnlyScreening m hm s.radius V).operator (p,s.marked (s.forcedMarks b)) := by
  classical
  intro b
  have hOp : U.operator p = V.operator p := by
    ext f : 1
    apply Lp.ext
    filter_upwards [U.operator_coe p f,V.operator_coe p f] with x h₁ h₂
    rw [h₁,h₂,hV x]
  have hEnergy : screeningEnergy m hm s.radius U p = screeningEnergy m hm s.radius V p := by
    unfold screeningEnergy
    rw [hOp]
  have hReg (x : UnitTorus) :
      x ∈ physicalActiveCandidateRegion m hm s.radius U (p,s.marked u) ↔
        x ∈ physicalActiveCandidateRegion m hm s.radius V (p,s.marked (s.forcedMarks b)) := by
    change (∃ i : Fin s.count, u i ≤ activationProbability s.radius.delta
      (screeningEnergy m hm s.radius U p (s.centre i)) ∧ dist x (s.centre i) ≤ 2*s.radius.width) ↔
      (∃ i : Fin s.count, s.forcedMarks b i ≤ activationProbability s.radius.delta
      (screeningEnergy m hm s.radius V p (s.centre i)) ∧ dist x (s.centre i) ≤ 2*s.radius.width)
    simp only [hEnergy,s.forcedMarks_active_iff,b,ScreeningLocationStage.activePattern,decide_eq_true_eq]
  ext f : 1
  apply Lp.ext
  filter_upwards [(physicalCandidateOnlyScreening m hm s.radius U).operator_coe (p,s.marked u) f,
    (physicalCandidateOnlyScreening m hm s.radius V).operator_coe (p,s.marked (s.forcedMarks b)) f]
    with x h₁ h₂
  rw [h₁,h₂]
  change ((U.value (p,x) - if x ∈ physicalActiveCandidateRegion m hm s.radius U (p,s.marked u)
      then 2*s.radius.radius⁻¹^2 else 0 : ℝ) : ℂ)*f x =
    ((V.value (p,x) - if x ∈ physicalActiveCandidateRegion m hm s.radius V (p,s.marked (s.forcedMarks b))
      then 2*s.radius.radius⁻¹^2 else 0 : ℝ) : ℂ)*f x
  rw [hV x,if_congr (hReg x) rfl rfl]

end FixedMass
