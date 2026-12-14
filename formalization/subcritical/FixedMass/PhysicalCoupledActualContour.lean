import FixedMass.PhysicalCoupledConditionalInsertion
import FixedMass.PhysicalConditionalBoundaryMeasurable
import FixedMass.PhysicalCoupledFrozenReadouts
import FixedMass.PhysicalCoupledRealInsertion
import FixedMass.PoissonTwoContourComparison
import FixedMass.PhysicalCoupledRareIndependence

/-! Recover the true conditional insertion expectation from its two
comparisons to the same frozen analytic reference. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledActualContour_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 2300000 in
theorem norm_actualConditionalInsertion_le_frozen_contrasts
    {J : Type*} {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (ξ ζ : C(UnitTorus, ℂ)) (φ : UnitTorusMollifier) (hε : 0 < ε)
    (S : Set UnitTorus) (hS : MeasurableSet S) (κ : C(UnitTorus, ℝ))
    (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (z : UnitTorus) (R : ℝ) (hLoc : LocationCondition z (ss++[s]) R)
    (hNoise : ∀ x, R < dist x z → ξ x = ζ x)
    {σ : ℝ} (hσ : 0 < σ) (hg : 0 < coupling strength ε)
    (x : UnitTorus) (v : ℝ≥0) (j : Finset J) (f : J → UnitTorusL2)
    (Clip : Set (ℝ × HistoryMarks (ss++[s]))) (hClip : MeasurableSet Clip) (E₀ E₁ : ℝ) :
    let r := s.radius.radius
    let g := coupling strength ε
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r S hS)
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    let P := rightFrozenPrefix m hm ss s V
    let b (u : ℝ × HistoryMarks (ss++[s])) := realizedHistory m hm u.1 u.1 (ss++[s]) U V u.2
    let X := leftFrozenCandidatePotential strength ε counterterm ξ m hm ss s U
    let Y₀ (a : History (ss++[s])) := rightFrozenCandidatePotential strength ε counterterm ζ m hm ss s V a none
    let Y₁ (a : History (ss++[s])) := rightFrozenCandidatePotential strength ε counterterm ζ m hm ss s V a (some x)
    let D := dampingSquareRoot (unitTorusMollifiedIndicator κ S hS)
    let θ (u : ℝ × HistoryMarks (ss++[s])) :=
      activationProbability s.radius.delta (screeningEnergy m hm s.radius (P (b u)) u.1 x)
    let μ := (gaussianReal 0 v).prod (historyMarkLaw (ss++[s]))
    (∀ᵐ u ∂μ, u ∉ Clip → ∀ y, |g*((ζ+(u.1 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) →
    ‖∫ u, (θ u : ℂ)*(localGaussianPhase m hm (Y₀ (b u)) D σ (g/r^2) g j f (u.1 : ℂ) -
        localGaussianPhase m hm (X (b u)) D σ (g/r^2) g j f (u.1 : ℂ)) ∂μ‖ ≤ E₀ →
    ‖∫ u, (θ u : ℂ)*(localGaussianPhase m hm (Y₁ (b u)) D σ (g/r^2) g j f (u.1 : ℂ) -
        localGaussianPhase m hm (X (b u)) D σ (g/r^2) g j f (u.1 : ℂ)) ∂μ‖ ≤ E₁ →
    ‖∫ u, actualConditionalInsertion m hm ss s V σ g j f x u ∂μ‖ ≤ E₀+E₁+4*μ.real Clip := by
  intro r g d U V P b X Y₀ Y₁ D θ μ hNoClip hE₀ hE₁
  let tt := ss++[s]
  let Z (W : History tt → UnitTorusOperator) (u : ℝ × HistoryMarks tt) :=
    localGaussianPhase m hm (W (b u)) D σ (g/r^2) g j f (u.1 : ℂ)
  let F := actualConditionalInsertion m hm ss s V σ g j f x
  have hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ := dampingSquareRoot_inner_symmetric _
  have hX (a : History tt) (u v : UnitTorusL2) : ⟪X a u,v⟫_ℂ = ⟪u,X a v⟫_ℂ :=
    leftFrozenCandidatePotential_inner_symmetric strength ε counterterm ξ m hm ss s U a u v
  have hY₀ (a : History tt) (u v : UnitTorusL2) : ⟪Y₀ a u,v⟫_ℂ = ⟪u,Y₀ a v⟫_ℂ :=
    rightFrozenCandidatePotential_inner_symmetric strength ε counterterm ζ m hm ss s V a none u v
  have hY₁ (a : History tt) (u v : UnitTorusL2) : ⟪Y₁ a u,v⟫_ℂ = ⟪u,Y₁ a v⟫_ℂ :=
    rightFrozenCandidatePotential_inner_symmetric strength ε counterterm ζ m hm ss s V a (some x) u v
  have hη : 0 ≤ g/r^2 := div_nonneg hg.le (sq_nonneg _)
  have hZM (W : History tt → UnitTorusOperator) (hW : ∀ b u w, ⟪W b u,w⟫_ℂ = ⟪u,W b w⟫_ℂ) : Measurable (Z W) :=
    measurable_realizedHistory_localGaussianPhase m hm tt U V W D hW hD hσ hη g j f
  have hZB (W : History tt → UnitTorusOperator) (hW : ∀ b u w, ⟪W b u,w⟫_ℂ = ⟪u,W b w⟫_ℂ)
      (u : ℝ × HistoryMarks tt) : ‖Z W u‖ ≤ 1 :=
    norm_localGaussianPhase_le_one m hm (W (b u)) D (hW _) hD hσ hη hg j f (by simp)
  have hθ (a : History tt) : Measurable (fun t : ℝ ↦
      activationProbability s.radius.delta (screeningEnergy m hm s.radius (P a) t x)) := by
    change Measurable (activationProbability s.radius.delta ∘
      fun t : ℝ ↦ screeningEnergy m hm s.radius (P a) t x)
    exact (activationProbability_continuous s.radius.delta).measurable.comp
      (measurable_probe_screeningEnergy m hm s.radius (P a) x)
  have hθM : Measurable θ := Complex.continuous_re.measurable.comp
    (measurable_realizedHistory_phase m hm tt U V (fun t a ↦
      (activationProbability s.radius.delta (screeningEnergy m hm s.radius (P a) t x) : ℂ))
      (fun a ↦ Complex.continuous_ofReal.measurable.comp (hθ a)))
  have hθB (u : ℝ × HistoryMarks tt) : 0 ≤ θ u ∧ θ u ≤ 1 :=
    ⟨activationProfile_nonneg _,activationProfile_le_one _⟩
  have hM : Measurable F := measurable_actualConditionalInsertion m hm ss s V σ g j f x
  have hFB (u : ℝ × HistoryMarks tt) : ‖F u‖ ≤ 2 :=
    norm_actualConditionalInsertion_le_two m hm ss s V hσ hg j f x u
  have hMatch : ∀ᵐ u ∂μ, u ∉ Clip → F u = (θ u : ℂ)*(Z Y₁ u-Z Y₀ u) := by
    refine hNoClip.mono (fun u hu hU ↦ ?_)
    have hShared := sharedInputs_of_locations m hm u.1 u.1 z tt R U V hLoc
      (fun y hy ↦ localizedGaussianScreeningInitial_value_eq_of_noise_eq hB strength ε counterterm ξ ζ d u.1 y (hNoise y hy))
    exact physicalCandidateOnlyInsertionObservable_eq_frozen_of_no_clip hB strength ε counterterm ξ ζ φ hε S hS κ
      hκ hκ₀ hMass m hm ss s u.2 u.1 σ j f x hShared (hu hU)
  exact norm_actual_addOne_integral_le_two_contrasts hClip F (Z X) (Z Y₀) (Z Y₁) θ hM
    (hZM X hX) (hZM Y₀ hY₀) (hZM Y₁ hY₁) hθM hFB (hZB X hX) (hZB Y₀ hY₀) (hZB Y₁ hY₁)
    hθB hMatch E₀ E₁ hE₀ hE₁

end PhysicalCoupledLocationStage
end
end FixedMass
