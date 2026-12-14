import FixedMass.PhysicalCoupledCandidateOnlyReplay
import FixedMass.PhysicalFrozenCandidateSymmetry

/-! Replaying a realized mark history identifies its actual readout with
the untruncated analytic boundary whenever the field is not clipped. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledRealBoundary_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalCandidateOnlyReadout_eq_localGaussianPhase_of_replay {J : Type*}
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (φ : UnitTorusMollifier) (hε : 0 < ε) (r : ℝ) (S : Set UnitTorus) (hS : MeasurableSet S)
    (κ : C(UnitTorus, ℝ)) (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (history : ScreeningLocationHistory ss)
    (s : ScreeningLocationStage) (b : Fin s.count → Bool) (σ t : ℝ)
    (j : Finset J) (f : J → UnitTorusL2) (actual : UnitTorusOperator) :
    let g := coupling strength ε
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r S hS)
    let U := physicalScreeningPath m hm
      (localizedGaussianScreeningInitial hB strength ε counterterm noise d)
      (screeningLocationHistorySteps ss history)
    let X := frozenPhysicalCandidatePotential strength ε counterterm noise m hm ss history s U b
    actual = (physicalCandidateOnlyScreening m hm s.radius U).operator (t,s.marked (s.forcedMarks b)) →
    (∀ y, |g*((noise+(t : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) →
    physicalScreeningPhaseReadout m hm σ g j f actual =
      localGaussianPhase m hm X (dampingSquareRoot (unitTorusMollifiedIndicator κ S hS))
        σ (g/r^2) g j f (t : ℂ) := by
  intro g d U X hActual hNoClip
  rw [hActual]
  exact physicalCandidateOnlyGaussianPhase_boundary_of_no_clip hB strength ε counterterm noise
    φ hε r S hS κ hκ hκ₀ hMass m hm ss history s b σ j f t hNoClip

end FixedMass

