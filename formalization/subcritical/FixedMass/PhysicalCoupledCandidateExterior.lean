import FixedMass.PhysicalCoupledStageMarks
import FixedMass.PhysicalCandidateOnlyPhase

/-! Exterior agreement also holds at the interpolated, candidate-only
stage, including after any forced insertion in the replaced region. -/

open Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledCandidateExterior_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem mem_activeCandidateRegion_forced_iff
    {Ω : Type*} [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m)
    (s : ScreeningLocationStage) (U : ScreeningPotentialSection Ω) (p : Ω)
    (bits : Fin s.count → Bool) (x : UnitTorus) :
    x ∈ physicalActiveCandidateRegion m hm s.radius U (p,s.marked (s.forcedMarks bits)) ↔
      ∃ i : Fin s.count, s.forcedMarks bits i ≤ 0 ∧ dist x (s.centre i) ≤ 2*s.radius.width := by
  have h (i : Fin s.count) : s.forcedMarks bits i ≤ 0 ↔ bits i = true := by
    cases hi : bits i <;> simp [ScreeningLocationStage.forcedMarks,hi]
  change (∃ i : Fin s.count, s.forcedMarks bits i ≤
      activationProbability s.radius.delta (screeningEnergy m hm s.radius U p (s.centre i)) ∧
      dist x (s.centre i) ≤ 2*s.radius.width) ↔ _
  simp only [s.forcedMarks_active_iff,h]

theorem physicalActiveCandidateRegion_coupled_eq_exterior
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ)
    (b : s.Pattern) (z : UnitTorus) (R : ℝ)
    (hLeft : ∀ i, dist (s.leftCentre i) z ≤ R) (hRight : ∀ i, dist (s.rightCentre i) z ≤ R)
    (x : UnitTorus) (hx : R+2*s.radius.width < dist x z) :
    let w := s.left.marked (s.left.forcedMarks (Fin.addCases b.1.1 b.2))
    let w' := s.right.marked (s.right.forcedMarks (Fin.addCases b.1.2 b.2))
    x ∈ physicalActiveCandidateRegion m hm s.radius U (p,w) ↔
      x ∈ physicalActiveCandidateRegion m hm s.radius V (q,w') := by
  intro w w'
  let F (c : UnitTorus × ℝ) := c.2 ≤ 0 ∧ dist x c.1 ≤ 2*s.radius.width
  let E := (screeningCentreRegion z R)ᶜ
  have hFar (c : UnitTorus × ℝ) (hc : F c) : c ∈ E := by
    change ¬dist c.1 z ≤ R
    intro hc'
    have h := dist_triangle x c.1 z
    linarith only [hx,h,hc.2,hc']
  have h := s.sameEntries_forced_marked_exterior b z R hLeft hRight F
  change (∃ i, F ((restrictCandidates E w).2 i)) ↔
    (∃ i, F ((restrictCandidates E w').2 i)) at h
  rw [exists_restrictCandidates_iff,exists_restrictCandidates_iff] at h
  have hEquiv (v : UnitTorusCandidate) :
      (∃ i, v.2 i ∈ E ∧ F (v.2 i)) ↔ (∃ i, F (v.2 i)) := by
    exact ⟨fun ⟨i,_,hi⟩ ↦ ⟨i,hi⟩,fun ⟨i,hi⟩ ↦ ⟨i,hFar _ hi,hi⟩⟩
  have hUnrestricted := (hEquiv w).symm.trans (h.trans (hEquiv w'))
  let bₗ : Fin s.left.count → Bool := Fin.addCases b.1.1 b.2
  let bᵣ : Fin s.right.count → Bool := Fin.addCases b.1.2 b.2
  have hL : x ∈ physicalActiveCandidateRegion m hm s.radius U (p,w) ↔ ∃ i, F (w.2 i) :=
    mem_activeCandidateRegion_forced_iff m hm s.left U p bₗ x
  have hR : x ∈ physicalActiveCandidateRegion m hm s.radius V (q,w') ↔ ∃ i, F (w'.2 i) :=
    mem_activeCandidateRegion_forced_iff m hm s.right V q bᵣ x
  exact hL.trans (hUnrestricted.trans hR.symm)

theorem physicalCandidateOnlyScreening_value_eq_exterior_of_coupled
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ)
    (b : s.Pattern) (z : UnitTorus) (R : ℝ)
    (hLeft : ∀ i, dist (s.leftCentre i) z ≤ R) (hRight : ∀ i, dist (s.rightCentre i) z ≤ R)
    (x : UnitTorus) (hx : R+2*s.radius.width < dist x z)
    (hU : U.value (p,x) = V.value (q,x)) :
    let w := s.left.marked (s.left.forcedMarks (Fin.addCases b.1.1 b.2))
    let w' := s.right.marked (s.right.forcedMarks (Fin.addCases b.1.2 b.2))
    (physicalCandidateOnlyScreening m hm s.radius U).value ((p,w),x) =
      (physicalCandidateOnlyScreening m hm s.radius V).value ((q,w'),x) := by
  classical
  intro w w'
  have hReg := physicalActiveCandidateRegion_coupled_eq_exterior s m hm U V p q b z R hLeft hRight x hx
  change U.value (p,x) -
        (if x ∈ physicalActiveCandidateRegion m hm s.radius U (p,w) then 2*s.radius.radius⁻¹^2 else 0) =
      V.value (q,x) -
        (if x ∈ physicalActiveCandidateRegion m hm s.radius V (q,w') then 2*s.radius.radius⁻¹^2 else 0)
  rw [hU,if_congr hReg rfl rfl]

end FixedMass
