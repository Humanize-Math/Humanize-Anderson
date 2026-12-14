import FixedMass.PhysicalCoupledFrozenTransfer
import FixedMass.PhysicalCoupledCountedLast
import FixedMass.PhysicalCoupledResidualExterior
import FixedMass.PhysicalReferenceEnergyEnvelope
import FixedMass.PhysicalCoupledCandidateOnlyReplay

/-! The two analytic contrasts used in the insertion contour, defined
from the shared frozen history and the true candidate-only stage. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledFrozenReadouts_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

def leftFrozenPrefix
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (U : ScreeningPotentialSection ℝ) (b : History (ss++[s])) :
    ScreeningPotentialSection ℝ :=
  physicalScreeningPath m hm U (screeningLocationHistorySteps (ss.map left)
    (leftHistory ss (splitHistoryLast s ss b).1))

def rightFrozenPrefix
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (V : ScreeningPotentialSection ℝ) (b : History (ss++[s])) :
    ScreeningPotentialSection ℝ :=
  physicalScreeningPath m hm V (screeningLocationHistorySteps (ss.map right)
    (rightHistory ss (splitHistoryLast s ss b).1))

def leftFrozenCandidatePotential (strength ε counterterm : ℝ) (ξ : C(UnitTorus, ℂ))
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (U : ScreeningPotentialSection ℝ) (b : History (ss++[s])) :
    UnitTorusOperator :=
  let k := splitHistoryLast s ss b
  frozenPhysicalCandidatePotential strength ε counterterm ξ m hm (ss.map left) (leftHistory ss k.1)
    s.left (leftFrozenPrefix m hm ss s U b) (Fin.addCases k.2.1.1 k.2.2)

def rightFrozenCandidatePotential (strength ε counterterm : ℝ) (ζ : C(UnitTorus, ℂ))
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (V : ScreeningPotentialSection ℝ) (b : History (ss++[s]))
    (insert : Option UnitTorus) : UnitTorusOperator :=
  let k := splitHistoryLast s ss b
  let a := Fin.addCases k.2.1.2 k.2.2
  let P := rightFrozenPrefix m hm ss s V b
  match insert with
  | none => frozenPhysicalCandidatePotential strength ε counterterm ζ m hm (ss.map right)
      (rightHistory ss k.1) s.right P a
  | some x => frozenPhysicalCandidatePotential strength ε counterterm ζ m hm (ss.map right)
      (rightHistory ss k.1) (s.right.withInsertedCentre x) P (Fin.cons true a)

theorem leftFrozenCandidatePotential_inner_symmetric
    (strength ε counterterm : ℝ) (ξ : C(UnitTorus, ℂ))
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (U : ScreeningPotentialSection ℝ) (b : History (ss++[s]))
    (u v : UnitTorusL2) :
    let X := leftFrozenCandidatePotential strength ε counterterm ξ m hm ss s U b
    ⟪X u,v⟫_ℂ = ⟪u,X v⟫_ℂ :=
  frozenPhysicalCandidatePotential_inner_symmetric strength ε counterterm ξ m hm _ _ _ _ _ u v

theorem rightFrozenCandidatePotential_inner_symmetric
    (strength ε counterterm : ℝ) (ζ : C(UnitTorus, ℂ))
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (V : ScreeningPotentialSection ℝ) (b : History (ss++[s]))
    (insert : Option UnitTorus) (u v : UnitTorusL2) :
    let Y := rightFrozenCandidatePotential strength ε counterterm ζ m hm ss s V b insert
    ⟪Y u,v⟫_ℂ = ⟪u,Y v⟫_ℂ := by
  cases insert <;> exact frozenPhysicalCandidatePotential_inner_symmetric strength ε counterterm ζ m hm _ _ _ _ _ u v

def leftFrozenCandidateReadOperator
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (U : ScreeningPotentialSection ℝ)
    (b : History (ss++[s])) (v : ℝ) : UnitTorusOperator :=
  let k := splitHistoryLast s ss b
  let w := s.left.marked (s.left.forcedMarks (Fin.addCases k.2.1.1 k.2.2))
  (physicalCandidateOnlyScreening m hm s.radius (leftFrozenPrefix m hm ss s U b)).operator (v,w)

def leftFrozenReferenceEnergy
    {J : Type*} (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (U : ScreeningPotentialSection ℝ)
    {E : Set UnitTorus} (hE : MeasurableSet E) (σ : ℝ)
    (j : Finset J) (f : J → UnitTorusL2) (b : History (ss++[s])) (v : ℝ) : ℝ :=
  ∑ i ∈ j, localResolventEnergy E hE s.radius.radius
    (terminalShiftedInverse m hm σ (leftFrozenCandidateReadOperator m hm ss s U b v)) (f i)

theorem measurable_leftFrozenReferenceEnergy
    {J : Type*} (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (U : ScreeningPotentialSection ℝ)
    {E : Set UnitTorus} (hE : MeasurableSet E) (σ : ℝ)
    (j : Finset J) (f : J → UnitTorusL2) (b : History (ss++[s])) :
    Measurable (leftFrozenReferenceEnergy m hm ss s U hE σ j f b) := by
  let k := splitHistoryLast s ss b
  let w := s.left.marked (s.left.forcedMarks (Fin.addCases k.2.1.1 k.2.2))
  let P := leftFrozenPrefix m hm ss s U b
  have hM (i : J) : Measurable (fun v ↦ terminalShiftedInverse m hm σ
      (leftFrozenCandidateReadOperator m hm ss s U b v) (f i)) :=
    (measurable_physicalReferenceCandidateInverse m hm s.radius P σ (f i)).comp
      (measurable_id.prodMk (measurable_const (a := w)))
  exact Finset.measurable_sum _ fun i _ ↦ measurable_localResolventEnergy_of_apply E hE s.radius.radius
    (fun v ↦ terminalShiftedInverse m hm σ (leftFrozenCandidateReadOperator m hm ss s U b v)) (f i) (hM i)

theorem leftFrozenReferenceEnergy_bounds
    {J : Type*} (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (U : ScreeningPotentialSection ℝ)
    {E : Set UnitTorus} (hE : MeasurableSet E) {σ : ℝ} (hσ : 0 < σ)
    (j : Finset J) (f : J → UnitTorusL2) (b : History (ss++[s])) (v : ℝ) :
    0 ≤ leftFrozenReferenceEnergy m hm ss s U hE σ j f b v ∧
      leftFrozenReferenceEnergy m hm ss s U hE σ j f b v ≤
        ((σ^2)⁻¹+s.radius.radius^4)*(∑ i ∈ j, ‖f i‖^2) := by
  let k := splitHistoryLast s ss b
  let w := s.left.marked (s.left.forcedMarks (Fin.addCases k.2.1.1 k.2.2))
  let P := physicalCandidateOnlyScreening m hm s.radius (leftFrozenPrefix m hm ss s U b)
  unfold leftFrozenReferenceEnergy
  constructor
  · exact Finset.sum_nonneg fun _ _ ↦ by unfold localResolventEnergy; positivity
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ localResolventEnergy_terminalShiftedInverse_le m hm hσ
      (P.operator (v,w)) (P.operator_inner_symmetric (v,w)) E hE s.radius.radius (f i)

theorem leftFrozenCandidateReadOperator_eq_realized
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (v : ℝ) (u : HistoryMarks (ss++[s])) (x : UnitTorus)
    (hShared : SharedInputs m hm v v (ss++[s]) U V) :
    let b := realizedHistory m hm v v (ss++[s]) U V u
    let marks := splitHistoryMarksLast s ss u
    let P := physicalScreeningPath m hm U (screeningLocationMarkedSteps (ss.map left) (leftHistoryMarks ss marks.1))
    let w := s.left.marked (Fin.addCases marks.2.1.1 marks.2.2)
    leftFrozenCandidateReadOperator m hm ss s U b v = (physicalCandidateOnlyScreening m hm s.radius P).operator (v,w) := by
  intro b marks P w
  have h := (candidateOnlyOperators_eq_frozen_realized m hm v v ss s U V hShared u x).1
  unfold leftFrozenCandidateReadOperator leftFrozenPrefix
  rw [show splitHistoryLast s ss b = _ from splitHistoryLast_realizedHistory m hm v v ss s U V u]
  exact h.symm

theorem rightFrozenPrefix_operator_lipschitzWith
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (V : ScreeningPotentialSection ℝ)
    (b : History (ss++[s])) {K : NNReal} (hV : LipschitzWith K V.operator) :
    LipschitzWith K (rightFrozenPrefix m hm ss s V b).operator :=
  operator_lipschitzWith_frozenPrefix m hm (ss.map right)
    (rightHistory ss (splitHistoryLast s ss b).1) V hV

set_option maxHeartbeats 2300000 in
theorem norm_coupled_frozen_contrast_le_reference
    {J : Type*} {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (ξ ζ : C(UnitTorus, ℂ)) (φ : UnitTorusMollifier) (hε : 0 < ε)
    (S : Set UnitTorus) (hS : MeasurableSet S) (κ : C(UnitTorus, ℝ))
    (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (b : History (ss++[s])) (z : UnitTorus) (R : ℝ)
    (hLoc : LocationCondition z (ss++[s]) R)
    (hNoise : ∀ x, R < dist x z → ξ x = ζ x)
    {K σ y : ℝ} (hK : 0 ≤ K) (hσ : 0 < σ) (hy : 0 < y)
    (hr₁ : s.radius.radius ≤ 1) (hδ : 0 < s.radius.delta)
    (hg : 0 < coupling strength ε) (ha : y*coupling strength ε ≤ 1)
    (G : LocalTransferGeometry s.radius.radius K) (hD : G.d = unitTorusMollifiedIndicator κ S hS)
    (hCut : ∀ x : UnitTorus, (G.χ x ≠ 0 ∨ G.θ x ≠ 0) →
      max (exteriorRadius ss R) (exteriorRadius ss R+max 0 (s.radius.width/2)+2*s.radius.width) < dist x z)
    (insert : Option UnitTorus)
    (hInsert : ∀ x ∈ insert.toList, ∀ u ∈ Metric.closedBall x (2*s.radius.width), G.χ u = 0 ∧ G.θ u = 0)
    (v : ℝ) (j : Finset J) (f : J → UnitTorusL2) (hf : ∀ i ∈ j, unitTorusL2Conjugation (f i) = f i) :
    let r := s.radius.radius
    let g := coupling strength ε
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r S hS)
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    let X := leftFrozenCandidatePotential strength ε counterterm ξ m hm ss s U b
    let Y := rightFrozenCandidatePotential strength ε counterterm ζ m hm ss s V b insert
    let D := dampingSquareRoot G.d
    (∀ x, |g*((ξ+(v : ℂ) • d : C(UnitTorus, ℂ)) x).re| ≤ B/ε^2) →
    (∀ x, |g*((ζ+(v : ℂ) • d : C(UnitTorus, ℂ)) x).re| ≤ B/ε^2) →
    physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta ((leftFrozenPrefix m hm ss s U b).operator v) →
    physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta ((rightFrozenPrefix m hm ss s V b).operator v) →
    ‖localGaussianPhase m hm Y D σ (g/r^2) g j f ((v : ℂ)+(y : ℂ)*Complex.I) -
        localGaussianPhase m hm X D σ (g/r^2) g j f ((v : ℂ)+(y : ℂ)*Complex.I)‖ ≤
      localTransferConstant 2 K*(r^2)⁻¹/(g^2*y) *
        ∑ i ∈ j, localResolventEnergy G.region G.region_measurable r
          (terminalShiftedInverse m hm σ (leftFrozenCandidateReadOperator m hm ss s U b v)) (f i) := by
  intro r g d U V X Y D hClip hClip' hGap hGap'
  let k := splitHistoryLast s ss b
  let T := exteriorRadius ss R+max 0 (s.radius.width/2)
  have hLocation := locationCondition_append hLoc
  have hLast := hLocation.2
  have hL : ∀ i, dist (s.leftCentre i) z ≤ T := hLast.1
  have hR : ∀ i, dist (s.rightCentre i) z ≤ T := hLast.2.1
  have hAgree (x : UnitTorus) (hx : R < dist x z) : U.value (v,x) = V.value (v,x) :=
    localizedGaussianScreeningInitial_value_eq_of_noise_eq hB strength ε counterterm ξ ζ d v x (hNoise x hx)
  let l := leftHistory ss k.1
  let p := rightHistory ss k.1
  let a (i : Fin s.left.count) : Bool := Fin.addCases k.2.1.1 k.2.2 i
  let a' (i : Fin s.right.count) : Bool := Fin.addCases k.2.1.2 k.2.2 i
  cases insert with
  | none =>
      have hχ := physicalCandidateOnlyScreening_coupled_operator_eq_after_cutoff m hm v v z ss R
        U V hLocation.1 hAgree k.1 s k.2 T hL hR G.χ (fun x hx ↦ hCut x (Or.inl hx))
      have hθ := physicalCandidateOnlyScreening_coupled_operator_eq_after_cutoff m hm v v z ss R
        U V hLocation.1 hAgree k.1 s k.2 T hL hR G.θ (fun x hx ↦ hCut x (Or.inr hx))
      have h := norm_frozenCandidatePhase_sub_le_reference_energy hB strength ε counterterm ξ ζ φ hε S hS κ hκ hκ₀ hMass
        m hm (ss.map left) (ss.map right) l p s.left s.right rfl a a'
        hK hσ hy hr₁ hδ hg ha G hD v j f hf hClip hClip' hGap hGap' hχ hθ
      exact h
  | some x =>
      have hIns := hInsert x (by simp)
      have hχ := physicalCandidateOnlyScreening_coupled_inserted_eq_after_cutoff m hm v v z ss R
        U V hLocation.1 hAgree k.1 s k.2 T hL hR x G.χ (fun w hw ↦ hCut w (Or.inl hw)) (fun w hw ↦ (hIns w hw).1)
      have hθ := physicalCandidateOnlyScreening_coupled_inserted_eq_after_cutoff m hm v v z ss R
        U V hLocation.1 hAgree k.1 s k.2 T hL hR x G.θ (fun w hw ↦ hCut w (Or.inr hw)) (fun w hw ↦ (hIns w hw).2)
      have h := norm_frozenCandidatePhase_sub_le_reference_energy hB strength ε counterterm ξ ζ φ hε S hS κ hκ hκ₀ hMass
        m hm (ss.map left) (ss.map right) l p s.left (s.right.withInsertedCentre x) rfl a (Fin.cons true a')
        hK hσ hy hr₁ hδ hg ha G hD v j f hf hClip hClip' hGap hGap' hχ hθ
      exact h

end PhysicalCoupledLocationStage
end
end FixedMass
