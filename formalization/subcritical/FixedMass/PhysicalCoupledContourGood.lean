import FixedMass.PhysicalCoupledCountedEnvelope
import FixedMass.PhysicalCoupledFrozenPrefixReplay
import FixedMass.PhysicalCoupledMarkedPrefixGap

/-! Outside the actual initial clipping event, the two real frozen
prefixes furnish the deterministic gaps used by the local contour. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledContourGood_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

theorem valid_splitHistoryMarksLast_prefix
    (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (u : HistoryMarks (ss++[s]))
    (hL : screeningLocationAllMarksInUnitInterval ((ss++[s]).map left) (leftHistoryMarks (ss++[s]) u))
    (hR : screeningLocationAllMarksInUnitInterval ((ss++[s]).map right) (rightHistoryMarks (ss++[s]) u)) :
    screeningLocationAllMarksInUnitInterval (ss.map left) (leftHistoryMarks ss (splitHistoryMarksLast s ss u).1) ∧
      screeningLocationAllMarksInUnitInterval (ss.map right) (rightHistoryMarks ss (splitHistoryMarksLast s ss u).1) := by
  induction ss with
  | nil => exact ⟨trivial,trivial⟩
  | cons a ss ih =>
      have h := ih u.2 hL.2 hR.2
      exact ⟨⟨hL.1,h.1⟩,⟨hR.1,h.2⟩⟩

theorem frozenContourClipped_compl
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ)
    (ξ ζ d : C(UnitTorus, ℂ)) (ss : List PhysicalCoupledLocationStage)
    (u : ℝ × HistoryMarks ss) (h : u ∉ frozenContourClipped B strength ε ξ ζ d ss) :
    (∀ y, |coupling strength ε*((ξ+(u.1 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) ∧
      (∀ y, |coupling strength ε*((ζ+(u.1 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) := by
  have hL : clampedPotential B strength ε (ξ+(u.1 : ℂ) • d) =
      rawPotential strength ε (ξ+(u.1 : ℂ) • d) :=
    not_ne_iff.mp (fun hL ↦ h (Or.inl hL))
  have hR : clampedPotential B strength ε (ζ+(u.1 : ℂ) • d) =
      rawPotential strength ε (ζ+(u.1 : ℂ) • d) :=
    not_ne_iff.mp (fun hR ↦ h (Or.inr hR))
  exact ⟨(clampedPotential_eq_iff hB _).mp hL,(clampedPotential_eq_iff hB _).mp hR⟩

set_option maxHeartbeats 1500000 in
theorem ae_frozenContourGood_of_valid_prefix_gaps
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (ξ ζ d : C(UnitTorus, ℂ)) (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (v : ℝ≥0) (z : UnitTorus) (R : ℝ) (hLoc : LocationCondition z (ss++[s]) R)
    (hNoise : ∀ a, R < dist a z → ξ a = ζ a) :
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    let b (u : ℝ × HistoryMarks (ss++[s])) := realizedHistory m hm u.1 u.1 (ss++[s]) U V u.2
    let μ := (gaussianReal 0 v).prod (historyMarkLaw (ss++[s]))
    (∀ t (u : ScreeningLocationMarks (ss.map left)),
      screeningLocationAllMarksInUnitInterval (ss.map left) u →
      physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta
        ((physicalScreeningPath m hm U (screeningLocationMarkedSteps (ss.map left) u)).operator t)) →
    (∀ t (u : ScreeningLocationMarks (ss.map right)),
      screeningLocationAllMarksInUnitInterval (ss.map right) u →
      physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta
        ((physicalScreeningPath m hm V (screeningLocationMarkedSteps (ss.map right) u)).operator t)) →
    ∀ᵐ u ∂μ, u ∉ frozenContourClipped B strength ε ξ ζ d (ss++[s]) →
      (∀ y, |coupling strength ε*((ξ+(u.1 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) ∧
      (∀ y, |coupling strength ε*((ζ+(u.1 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) ∧
      physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta ((leftFrozenPrefix m hm ss s U (b u)).operator u.1) ∧
      physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta ((rightFrozenPrefix m hm ss s V (b u)).operator u.1) := by
  intro U V b μ hG₀ hG₁
  have hValid : ∀ᵐ u ∂μ,
      screeningLocationAllMarksInUnitInterval ((ss++[s]).map left) (leftHistoryMarks (ss++[s]) u.2) ∧
      screeningLocationAllMarksInUnitInterval ((ss++[s]).map right) (rightHistoryMarks (ss++[s]) u.2) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_historyMarks_both_valid (ss++[s]))
  filter_upwards [hValid] with u hu hOutside
  obtain ⟨h₀,h₁⟩ := frozenContourClipped_compl hB strength ε ξ ζ d (ss++[s]) u hOutside
  have hShared : SharedInputs m hm u.1 u.1 (ss++[s]) U V :=
    sharedInputs_of_locations m hm u.1 u.1 z (ss++[s]) R U V hLoc
      (fun p hp ↦ localizedGaussianScreeningInitial_value_eq_of_noise_eq hB strength ε counterterm ξ ζ d u.1 p (hNoise p hp))
  obtain ⟨hv₀,hv₁⟩ := valid_splitHistoryMarksLast_prefix ss s u.2 hu.1 hu.2
  refine ⟨h₀,h₁,?_,?_⟩
  · rw [leftFrozenPrefix_operator_eq_actual m hm ss s U V u.1 u.2]
    exact hG₀ u.1 _ hv₀
  · rw [rightFrozenPrefix_operator_eq_actual m hm ss s U V u.1 u.2 hShared]
    exact hG₁ u.1 _ hv₁

end PhysicalCoupledLocationStage
end
end FixedMass
