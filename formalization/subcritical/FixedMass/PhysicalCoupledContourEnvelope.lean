import FixedMass.PhysicalCoupledFrozenReadouts
import FixedMass.PhysicalConditionalLocalComparison
import FixedMass.PoissonRealEnvelope

/-! Conditional contour bounds for the actual two frozen history
contrasts against the common absorbed reference energy. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledContourEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 3200000 in
theorem norm_coupled_frozen_real_contrast_le_envelope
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
    (insert : Option UnitTorus)
    (hInsert : ∀ x ∈ insert.toList, ∀ u ∈ Metric.closedBall x (2*s.radius.width), G.χ u = 0 ∧ G.θ u = 0)
    (hProfile : ∀ x, M < dist x z → G.d x = 0)
    (x : UnitTorus) {v : ℝ≥0} (hv : v ≠ 0) (j : Finset J) (f : J → UnitTorusL2)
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
    let X := leftFrozenCandidatePotential strength ε counterterm ξ m hm ss s U
    let Y (a : History (ss++[s])) := rightFrozenCandidatePotential strength ε counterterm ζ m hm ss s V a insert
    let D := dampingSquareRoot G.d
    let θ (u : ℝ × HistoryMarks (ss++[s])) :=
      activationProbability s.radius.delta (screeningEnergy m hm s.radius (P (b u)) u.1 x)
    let Rare := {u : ℝ × HistoryMarks (ss++[s]) | u.1 ∈ physicalActivationScoreEvent m hm s.radius (P (b u)) x}
    let C (u : ℝ × HistoryMarks (ss++[s])) := |u.1| / (v : ℝ) +
      (physicalActivationScoreConstant s.radius k : ℝ)*(8+32*Real.exp 2) +
      historyRelativeRareCount A L m hm k z M u.1 ((ss++[s]).map left) U (leftHistory (ss++[s]) (b u)) +
      historyRelativeRareCount A L m hm k z M u.1 ((ss++[s]).map right) V (rightHistory (ss++[s]) (b u))
    let Ref (u : ℝ × HistoryMarks (ss++[s])) :=
      leftFrozenReferenceEnergy m hm ss s U G.region_measurable σ j f (b u) u.1
    let c := localTransferConstant 2 K*(r^2)⁻¹/(g^2)
    let μ := (gaussianReal 0 v).prod (historyMarkLaw (ss++[s]))
    (∀ a ∈ ss++[s], (physicalActivationScoreConstant a.radius k : ℝ)*
      (32*Real.exp 2*Real.exp (-(A*L))) ≤ E) →
    (∀ᵐ u ∂μ, u ∉ Clip →
      (∀ y, |g*((ξ+(u.1 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) ∧
      (∀ y, |g*((ζ+(u.1 : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) ∧
      physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta ((leftFrozenPrefix m hm ss s U (b u)).operator u.1) ∧
      physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta ((P (b u)).operator u.1)) →
    ‖∫ u, (θ u : ℂ)*(localGaussianPhase m hm (Y (b u)) D σ (g/r^2) g j f (u.1 : ℂ) -
        localGaussianPhase m hm (X (b u)) D σ (g/r^2) g j f (u.1 : ℂ)) ∂μ‖ ≤
      c*(∫ u, Rare.indicator Ref u ∂μ)+2*μ.real Clip+
      Real.exp (-10*L)*(2*∫ u, Rare.indicator C u ∂μ) +
      10*L*c*(∫ u, Rare.indicator (fun p ↦ C p*Ref p) u ∂μ) +
      2*(∫ u, Clip.indicator (Rare.indicator C) u ∂μ)+4*(batchHistorySize (ss++[s]) : ℝ)*E := by
  intro r g d k U V P b X Y D θ Rare C Ref c μ hScore hGood
  let tt := ss++[s]
  have hδs : 0 < s.radius.delta := hδ s (by simp)
  have hd := norm_coordinateProfile_localCube_le φ hε r S hS κ hκ hκ₀ hMass
  have hU : LipschitzWith k U.operator :=
    localizedGaussianScreeningInitial_operator_lipschitzWith hB strength ε counterterm ξ d (sq_nonneg _) hd
  have hV : LipschitzWith k V.operator :=
    localizedGaussianScreeningInitial_operator_lipschitzWith hB strength ε counterterm ζ d (sq_nonneg _) hd
  have hP (a : History tt) : LipschitzWith k (P a).operator :=
    rightFrozenPrefix_operator_lipschitzWith m hm ss s V a hV
  have hUoff (a v : ℝ) (p : UnitTorus) (hp : M < dist p z) : U.value (a,p) = U.value (v,p) := by
    have hZ : d p = 0 := by
      rw [show d p = ((r⁻¹^2 * unitTorusMollifiedIndicator κ S hS p : ℝ) : ℂ) from
        φ.coordinateProfile_localCube_eq hε r S hS κ hκ p,← hD,hProfile p hp,mul_zero,Complex.ofReal_zero]
    simp [U,localizedGaussianScreeningInitial,clampedScreeningInitial,ScreeningPotentialSection.initial,clampedPotential,hZ]
  have hVoff (a v : ℝ) (p : UnitTorus) (hp : M < dist p z) : V.value (a,p) = V.value (v,p) := by
    have hZ : d p = 0 := by
      rw [show d p = ((r⁻¹^2 * unitTorusMollifiedIndicator κ S hS p : ℝ) : ℂ) from
        φ.coordinateProfile_localCube_eq hε r S hS κ hκ p,← hD,hProfile p hp,mul_zero,Complex.ofReal_zero]
    simp [V,localizedGaussianScreeningInitial,clampedScreeningInitial,ScreeningPotentialSection.initial,clampedPotential,hZ]
  have hX (a : History tt) (u v : UnitTorusL2) : ⟪X a u,v⟫_ℂ = ⟪u,X a v⟫_ℂ :=
    frozenPhysicalCandidatePotential_inner_symmetric strength ε counterterm ξ m hm _ _ _ _ _ u v
  have hY (a : History tt) (u v : UnitTorusL2) : ⟪Y a u,v⟫_ℂ = ⟪u,Y a v⟫_ℂ := by
    cases insert <;> exact frozenPhysicalCandidatePotential_inner_symmetric strength ε counterterm ζ m hm _ _ _ _ _ u v
  have hSym : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ := dampingSquareRoot_inner_symmetric G.d
  have hRef : Measurable Ref := Complex.continuous_re.measurable.comp
    (measurable_realizedHistory_phase m hm tt U V
      (fun t a ↦ (leftFrozenReferenceEnergy m hm ss s U G.region_measurable σ j f a t : ℂ))
      (fun a ↦ Complex.continuous_ofReal.measurable.comp
        (measurable_leftFrozenReferenceEnergy m hm ss s U G.region_measurable σ j f a)))
  have hRefB (u : ℝ × HistoryMarks tt) : 0 ≤ Ref u ∧ Ref u ≤ ((σ^2)⁻¹+r^4)*(∑ i ∈ j, ‖f i‖^2) :=
    leftFrozenReferenceEnergy_bounds m hm ss s U G.region_measurable hσ j f (b u) u.1
  have hc : 0 ≤ c := by unfold c localTransferConstant; positivity
  have hEta : 0 ≤ g/r^2 := div_nonneg hg.le (sq_nonneg _)
  have hTD := ae_hasDerivs_activationHistoryTree A L m hm k z M tt U V hU hV hδ hUoff hVoff
  have hTS := ae_of_all (volume : Measure ℝ) fun t ↦ activationHistoryTree_scoreBound hA hL hAL
    m hm k z M t E tt U V hU hV hδ hScore
  let H := ((σ^2)⁻¹+r^4)*(∑ i ∈ j, ‖f i‖^2)
  have hTransfer (y : ℝ) (hy : 0 < y) (hy₁ : y ≤ 1) :
      ∀ᵐ u ∂μ, u ∉ Clip →
      ‖localGaussianPhase m hm (Y (b u)) D σ (g/r^2) g j f ((u.1 : ℂ)+(y : ℂ)*Complex.I) -
        localGaussianPhase m hm (X (b u)) D σ (g/r^2) g j f ((u.1 : ℂ)+(y : ℂ)*Complex.I)‖ ≤
      (c*y⁻¹)*Ref u := by
    refine hGood.mono (fun u hu hOutside ↦ ?_)
    obtain ⟨hCl,hCl',hGap,hGap'⟩ := hu hOutside
    have hMul : y*coupling strength ε ≤ 1 := mul_le_one₀ hy₁ hg.le hg₁
    have hG := norm_coupled_frozen_contrast_le_reference hB strength ε counterterm ξ ζ φ hε S hS κ hκ hκ₀ hMass
      m hm ss s (b u) z R hLoc hNoise hK hσ hy hr₁ hδs hg hMul G hD hCut insert hInsert
      u.1 j f hf hCl hCl' hGap hGap'
    have hFactor : localTransferConstant 2 K*(r^2)⁻¹/(g^2*y) = c*y⁻¹ := by
      unfold c
      rw [div_mul_eq_div_div,div_eq_mul_inv (localTransferConstant 2 K*(r^2)⁻¹/(g^2)) y]
    rw [← hFactor]
    exact hG
  have h := norm_actual_conditional_inserted_phase_le_reference_envelope
    A L m hm k z M E hE tt U V hU hV hδ s.radius hδs hv x P hP j f X Y D hX hY hSym
    hσ hEta hg hL.le hc Ref hRef H hRefB Clip hClip hTD hTS hTransfer
  simpa only [Complex.ofReal_zero,zero_mul,add_zero] using h

end PhysicalCoupledLocationStage
end
end FixedMass
