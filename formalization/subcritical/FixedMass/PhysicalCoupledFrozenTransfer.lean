import FixedMass.PhysicalCoupledInsertedOperators
import FixedMass.PhysicalCoupledLocalPhaseTransfer
import FixedMass.PhysicalFrozenCandidateSymmetry

/-! The cutoff comparison for the literal uninserted and inserted
candidate-only operators on the two frozen physical histories. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledFrozenTransfer_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
/-- On the two no-clipping events and the two true pre-stage gaps, the
local complex resolvent contrast uses just the absorbed reference energy. -/
theorem norm_frozenCandidatePhase_sub_le_reference_energy
    {J : Type*} {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (ξ ζ : C(UnitTorus, ℂ)) (φ : UnitTorusMollifier) (hε : 0 < ε)
    (S : Set UnitTorus) (hS : MeasurableSet S) (κ : C(UnitTorus, ℝ))
    (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    (m : ℝ) (hm : 0 < m) (ss tt : List ScreeningLocationStage)
    (b : ScreeningLocationHistory ss) (a : ScreeningLocationHistory tt)
    (s t : ScreeningLocationStage) (hRadius : t.radius = s.radius)
    (p : Fin s.count → Bool) (q : Fin t.count → Bool)
    {K σ y : ℝ} (hK : 0 ≤ K) (hσ : 0 < σ) (hy : 0 < y)
    (hr₁ : s.radius.radius ≤ 1) (hδ : 0 < s.radius.delta)
    (hg : 0 < coupling strength ε) (ha : y*coupling strength ε ≤ 1)
    (G : LocalTransferGeometry s.radius.radius K)
    (hD : G.d = unitTorusMollifiedIndicator κ S hS) (v : ℝ)
    (j : Finset J) (f : J → UnitTorusL2) (hf : ∀ i ∈ j, unitTorusL2Conjugation (f i) = f i) :
    let r := s.radius.radius
    let g := coupling strength ε
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r S hS)
    let U := physicalScreeningPath m hm
      (localizedGaussianScreeningInitial hB strength ε counterterm ξ d)
      (screeningLocationHistorySteps ss b)
    let V := physicalScreeningPath m hm
      (localizedGaussianScreeningInitial hB strength ε counterterm ζ d)
      (screeningLocationHistorySteps tt a)
    let X := frozenPhysicalCandidatePotential strength ε counterterm ξ m hm ss b s U p
    let Y := frozenPhysicalCandidatePotential strength ε counterterm ζ m hm tt a t V q
    let w := s.marked (s.forcedMarks p)
    let w' := t.marked (t.forcedMarks q)
    let P := physicalCandidateOnlyScreening m hm s.radius U
    let Q := physicalCandidateOnlyScreening m hm s.radius V
    let D := dampingSquareRoot G.d
    (∀ x, |g*((ξ+(v : ℂ) • d : C(UnitTorus, ℂ)) x).re| ≤ B/ε^2) →
    (∀ x, |g*((ζ+(v : ℂ) • d : C(UnitTorus, ℂ)) x).re| ≤ B/ε^2) →
    physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta (U.operator v) →
    physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta (V.operator v) →
    (∀ u, P.operator (v,w) (torusMultiplication G.χ u) = Q.operator (v,w') (torusMultiplication G.χ u)) →
    (∀ u, P.operator (v,w) (torusMultiplication G.θ u) = Q.operator (v,w') (torusMultiplication G.θ u)) →
    ‖localGaussianPhase m hm Y D σ (g/r^2) g j f ((v : ℂ)+(y : ℂ)*Complex.I) -
        localGaussianPhase m hm X D σ (g/r^2) g j f ((v : ℂ)+(y : ℂ)*Complex.I)‖ ≤
      localTransferConstant 2 K*(r^2)⁻¹/(g^2*y) *
        ∑ i ∈ j, localResolventEnergy G.region G.region_measurable r
          (terminalShiftedInverse m hm σ (P.operator (v,w))) (f i) := by
  intro r g d U V X Y w w' P Q D hClip hClip' hGap hGap' hχ hθ
  have h₀ : localGaussianRealPotential X D (g/r^2) v = -P.operator (v,w) := by
    dsimp only [D]
    rw [hD]
    exact physicalCandidateOnlyGaussianRealPotential_eq_of_no_clip hB strength ε counterterm ξ
      φ hε r S hS κ hκ hκ₀ hMass m hm ss b s p v hClip
  have h₁ : localGaussianRealPotential Y D (g/r^2) v = -Q.operator (v,w') := by
    dsimp only [D]
    rw [hD]
    calc
      _ = -(physicalCandidateOnlyScreening m hm t.radius V).operator (v,w') :=
        physicalCandidateOnlyGaussianRealPotential_eq_of_no_clip hB strength ε counterterm ζ
          φ hε r S hS κ hκ hκ₀ hMass m hm tt a t q v hClip'
      _ = -Q.operator (v,w') := by simp only [hRadius,Q]
  exact norm_localGaussianPhase_sub_le_physical_reference_energy m hm X Y
    s.radius.radius_pos hr₁ (by norm_num) hK hσ hy hg ha G P Q (v,w) (v,w') v hχ hθ
    (physicalCandidateOnlyScreening_coercivity m hm s.radius U (v,w) hδ hGap)
    (physicalCandidateOnlyScreening_coercivity m hm s.radius V (v,w') hδ hGap') j f hf h₀ h₁

end
end FixedMass
