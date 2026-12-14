import FixedMass.PhysicalCoupledLocalOperators

/-! An activated insertion has no effect after a cutoff vanishing on
the candidate's own modification region. -/

open Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ContinuousMap ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalInsertedExterior_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalCandidateOnlyScreening_insert_operator_eq_after_cutoff
    {Ω : Type*} [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m)
    (s : ScreeningRadius) (U : ScreeningPotentialSection Ω) (p : Ω) (w : UnitTorusCandidate) (x : UnitTorus)
    (χ : C(UnitTorus, ℂ)) (hχ : ∀ y ∈ Metric.closedBall x (2*s.width), χ y = 0)
    (u : UnitTorusL2) :
    (physicalCandidateOnlyScreening m hm s U).operator (p,insertCandidate (x,(-1 : ℝ)) w)
        (torusMultiplication χ u) =
      (physicalCandidateOnlyScreening m hm s U).operator (p,w) (torusMultiplication χ u) := by
  classical
  apply ScreeningPotentialSection.operator_mul_eq_of_matching_cutoff
  intro y hy
  have hOut : y ∉ Metric.closedBall x (2*s.width) := fun h ↦ hy (hχ y h)
  have hθ : (-1 : ℝ) ≤ activationProbability s.delta (screeningEnergy m hm s U p x) :=
    (by norm_num : (-1 : ℝ) ≤ 0).trans (activationProfile_nonneg _)
  have hReg : y ∈ physicalActiveCandidateRegion m hm s U (p,insertCandidate (x,(-1 : ℝ)) w) ↔
      y ∈ physicalActiveCandidateRegion m hm s U (p,w) := by
    rw [physicalActiveCandidateRegion_insert,if_pos hθ,mem_union,or_iff_left hOut]
  change U.value (p,y) - (if y ∈ physicalActiveCandidateRegion m hm s U (p,insertCandidate (x,(-1 : ℝ)) w)
      then 2*s.radius⁻¹^2 else 0) =
    U.value (p,y) - (if y ∈ physicalActiveCandidateRegion m hm s U (p,w) then 2*s.radius⁻¹^2 else 0)
  rw [if_congr hReg rfl rfl]

end FixedMass
