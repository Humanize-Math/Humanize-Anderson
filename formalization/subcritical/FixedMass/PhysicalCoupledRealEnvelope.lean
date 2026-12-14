import FixedMass.PhysicalCoupledActualContour
import FixedMass.PhysicalCoupledContourEnvelope
import FixedMass.PhysicalCoupledContourScoreMeasurable

/-! The two contour comparisons bound the true add-one phase by
one integrable real envelope on the realized conditional histories. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledRealEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 2600000 in
theorem norm_actualConditionalInsertion_le_local_real_envelope
    {J : Type*} {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (ξ ζ : C(UnitTorus, ℂ)) (φ : UnitTorusMollifier) (hε : 0 < ε)
    (S : Set UnitTorus) (hS : MeasurableSet S) (κ : C(UnitTorus, ℝ))
    (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (z : UnitTorus) (R M : ℝ) (hLoc : LocationCondition z (ss++[s]) R)
    (hNoise : ∀ x, R < dist x z → ξ x = ζ x)
    {K σ : ℝ} (hK : 0 ≤ K) (hσ : 0 < σ)
    (hr₁ : s.radius.radius ≤ 1) (hδ : ∀ a ∈ ss++[s], 0 < a.radius.delta)
    (hg : 0 < coupling strength ε) (hg₁ : coupling strength ε ≤ 1)
    (G : LocalTransferGeometry s.radius.radius K) (hD : G.d = unitTorusMollifiedIndicator κ S hS)
    (hCut : ∀ x : UnitTorus, (G.χ x ≠ 0 ∨ G.θ x ≠ 0) →
      max (exteriorRadius ss R) (exteriorRadius ss R+max 0 (s.radius.width/2)+2*s.radius.width) < dist x z)
    (x : UnitTorus) (hInsert : ∀ u ∈ Metric.closedBall x (2*s.radius.width), G.χ u = 0 ∧ G.θ u = 0)
    (hProfile : ∀ x, M < dist x z → G.d x = 0)
    {v : ℝ≥0} (hv : v ≠ 0) (j : Finset J) (f : J → UnitTorusL2)
    (hf : ∀ i ∈ j, unitTorusL2Conjugation (f i) = f i)
    {A L E : ℝ} (hA : 0 < A) (hL : 0 < L) (hAL : 1 ≤ A*L) (hE : 0 ≤ E)
    (Clip : Set (ℝ × HistoryMarks (ss++[s]))) (hClip : MeasurableSet Clip) :
    let r := s.radius.radius
    let g := coupling strength ε
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r S hS)
    let k : ℝ≥0 := ⟨|g| * r⁻¹^2,mul_nonneg (abs_nonneg _) (sq_nonneg _)⟩
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    let P := rightFrozenPrefix m hm ss s V
    let b (u : ℝ × HistoryMarks (ss++[s])) := realizedHistory m hm u.1 u.1 (ss++[s]) U V u.2
    let Rare := frozenContourRare m hm ss s U V x
    let C := frozenContourScore A L m hm k z M (ss++[s]) U V s.radius v
    let Ref (u : ℝ × HistoryMarks (ss++[s])) :=
      leftFrozenReferenceEnergy m hm ss s U G.region_measurable σ j f (b u) u.1
    let c := localTransferConstant 2 K*(r^2)⁻¹/(g^2)
    let μ := (gaussianReal 0 v).prod (historyMarkLaw (ss++[s]))
    let err := fun _ : ℝ × HistoryMarks (ss++[s]) ↦ 4*(batchHistorySize (ss++[s]) : ℝ)*E
    let env := fun u ↦ 2*poissonReferenceEnvelope Rare Clip Ref C err L c u +
      4*Clip.indicator (fun _ ↦ (1 : ℝ)) u
    (∀ a ∈ ss++[s], (physicalActivationScoreConstant a.radius k : ℝ)*
      (32*Real.exp 2*Real.exp (-(A*L))) ≤ E) →
    (∀ᵐ u ∂μ, u ∉ Clip →
      (∀ y, |g*((ξ+(u.1 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) ∧
      (∀ y, |g*((ζ+(u.1 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) ∧
      physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta ((leftFrozenPrefix m hm ss s U (b u)).operator u.1) ∧
      physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta ((P (b u)).operator u.1)) →
    Integrable env μ ∧
    ‖∫ u, actualConditionalInsertion m hm ss s V σ g j f x u ∂μ‖ ≤ ∫ u, env u ∂μ := by
  intro r g d k U V P b Rare C Ref c μ err env hScore hGood
  let tt := ss++[s]
  have hRM : MeasurableSet Rare := measurableSet_frozenContourRare m hm ss s U V x
  have hCM : Measurable C := measurable_frozenContourScore A L m hm k z M tt U V s.radius v
  have hCI : Integrable C μ := integrable_frozenContourScore A L m hm k z M tt U V s.radius v
  have hC₀ (u : ℝ × HistoryMarks tt) : 0 ≤ C u :=
    frozenContourScore_nonneg A L m hm k z M tt U V s.radius v u
  have hRefM : Measurable Ref := Complex.continuous_re.measurable.comp
    (measurable_realizedHistory_phase m hm tt U V
      (fun t a ↦ (leftFrozenReferenceEnergy m hm ss s U G.region_measurable σ j f a t : ℂ))
      (fun a ↦ Complex.continuous_ofReal.measurable.comp
        (measurable_leftFrozenReferenceEnergy m hm ss s U G.region_measurable σ j f a)))
  let H := ((σ^2)⁻¹+r^4)*(∑ i ∈ j, ‖f i‖^2)
  have hRefB (u : ℝ × HistoryMarks tt) : 0 ≤ Ref u ∧ Ref u ≤ H :=
    leftFrozenReferenceEnergy_bounds m hm ss s U G.region_measurable hσ j f (b u) u.1
  have hRefI : Integrable Ref μ := (integrable_const H).mono' hRefM.aestronglyMeasurable
    (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hRefB u).1]; exact (hRefB u).2)
  have hCR : Integrable (fun u ↦ C u*Ref u) μ :=
    (hCI.mul_const H).mono' (hCM.mul hRefM).aestronglyMeasurable (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hC₀ u) (hRefB u).1)]
      exact mul_le_mul_of_nonneg_left (hRefB u).2 (hC₀ u))
  have hErr : Integrable err μ := integrable_const _
  have hEnv₀ := integrable_poissonReferenceEnvelope hRM hClip hRefI hCI hCR hErr L c
  have hInd := (integrable_const (μ := μ) (1 : ℝ)).indicator hClip
  have hEnv : Integrable env μ := (hEnv₀.const_mul 2).add (hInd.const_mul 4)
  let E₀ := ∫ u, poissonReferenceEnvelope Rare Clip Ref C err L c u ∂μ
  have hIntegral := integral_poissonReferenceEnvelope hRM hClip hRefI hCI hCR hErr L c
  have hErrEq : (∫ u, err u ∂μ) = 4*(batchHistorySize tt : ℝ)*E := by simp [err,tt,μ]
  rw [hErrEq] at hIntegral
  have hContour (insert : Option UnitTorus)
      (hIn : ∀ y ∈ insert.toList, ∀ u ∈ Metric.closedBall y (2*s.radius.width), G.χ u = 0 ∧ G.θ u = 0) :=
    norm_coupled_frozen_real_contrast_le_envelope hB strength ε counterterm ξ ζ φ hε S hS κ hκ hκ₀ hMass
      m hm ss s z R M hLoc hNoise hK hσ hr₁ hδ hg hg₁ G hD hCut insert hIn hProfile x hv j f hf
      hA hL hAL hE Clip hClip hScore hGood
  have h₀ := hContour none (by simp)
  have h₁ := hContour (some x) (by simpa using hInsert)
  let X := leftFrozenCandidatePotential strength ε counterterm ξ m hm ss s U
  let Y (o : Option UnitTorus) (a : History tt) :=
    rightFrozenCandidatePotential strength ε counterterm ζ m hm ss s V a o
  let D := dampingSquareRoot (unitTorusMollifiedIndicator κ S hS)
  let θ (u : ℝ × HistoryMarks tt) := activationProbability s.radius.delta (screeningEnergy m hm s.radius (P (b u)) u.1 x)
  have hC (o : Option UnitTorus) (ho : o = none ∨ o = some x) :
      ‖∫ u, (θ u : ℂ)*(localGaussianPhase m hm (Y o (b u)) D σ (g/r^2) g j f (u.1 : ℂ) -
        localGaussianPhase m hm (X (b u)) D σ (g/r^2) g j f (u.1 : ℂ)) ∂μ‖ ≤ E₀ := by
    unfold E₀
    rw [hIntegral]
    have hD' : D = dampingSquareRoot G.d := congrArg dampingSquareRoot hD.symm
    rw [hD']
    rcases ho with rfl|rfl
    · exact h₀
    · exact h₁
  have hRight := hGood.mono (fun u hu ho ↦ (hu ho).2.1)
  have hBound := norm_actualConditionalInsertion_le_frozen_contrasts hB strength ε counterterm ξ ζ φ hε
    S hS κ hκ hκ₀ hMass m hm ss s z R hLoc hNoise hσ hg x v j f Clip hClip E₀ E₀
    hRight (hC none (Or.inl rfl)) (hC (some x) (Or.inr rfl))
  refine ⟨hEnv,hBound.trans ?_⟩
  change E₀+E₀+4*μ.real Clip ≤ ∫ u, env u ∂μ
  rw [← two_contour_envelopes_add_clipping hRM hClip hRefI hCI hCR hErr L c]
  change E₀+E₀+4*μ.real Clip ≤ 2*E₀+4*μ.real Clip
  linarith

end PhysicalCoupledLocationStage
end
end FixedMass
