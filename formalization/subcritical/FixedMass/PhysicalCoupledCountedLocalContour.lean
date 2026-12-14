import FixedMass.PhysicalCoupledRealEnvelope
import FixedMass.PhysicalCoupledContourGood
import FixedMass.PhysicalCoupledCountedRadii
import FixedMass.PhysicalCoupledContourConstants

/-! The actual fixed-count, fixed-centre phase is bounded by the raw
Poisson envelope with the geometric squared-radius score constants. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledCountedLocalContour_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

open PhysicalCoupledLocationStage

set_option maxHeartbeats 4200000 in
theorem norm_countedResidualInsertion_le_physical_contour
    {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (hq : ∀ i, (q i).radius ≤ (q (Fin.last n)).radius)
    {δ : ℝ} (hδ : 0 < δ) (hqδ : ∀ i, (q i).delta = δ)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2)
    (hf : ∀ i ∈ j, unitTorusL2Conjugation (f i) = f i)
    (ξ ζ : C(UnitTorus, ℂ)) (v : ℝ≥0) (hv : v ≠ 0)
    (k₀ k₁ : Fin (n+1) → ℕ) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) (hA : A ⊆ Metric.closedBall z R) (hAm : MeasurableSet A)
    (hNoise : ∀ a, R < dist a z → ξ a = ζ a)
    (φ : UnitTorusMollifier) (hε : 0 < ε) (T : Set UnitTorus) (hT : MeasurableSet T)
    (κ : C(UnitTorus, ℝ)) (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    {K : ℝ} (hK : 0 ≤ K) (G : LocalTransferGeometry (q (Fin.last n)).radius K)
    (hD : G.d = unitTorusMollifiedIndicator κ T hT)
    (E : Set UnitTorus) (hEm : MeasurableSet E) (M a L : ℝ) (ha : 0 < a) (hL : 0 < L) (haL : 1 ≤ a*L)
    (hProfile : ∀ x, M < dist x z → G.d x = 0)
    (hE : ∀ i, Metric.closedBall z (M+(q i).width/2) ⊆ E)
    (hR₁ : (q (Fin.last n)).radius ≤ 1) (hg : 0 < coupling strength ε) (hg₁ : coupling strength ε ≤ 1) :
    let r := (q (Fin.last n)).radius
    let ss := physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R
    let s := physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    let S (i : Fin (n+1)) := Metric.closedBall z (physicalCoupledStageRegionRadius R q i)
    let ν₀ := ActivationDecisionTree.uniformMark.prod ActivationDecisionTree.uniformMark
    let ν₁ := ActivationDecisionTree.uniformMark
    let μ₀ := (gaussianReal 0 v).prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))
    let map (u : ℝ × ((∀ i, Fin (k₀ i) → ℝ × ℝ) × (∀ i, Fin (k₁ i) → ℝ))) :=
      joinCountedSchedules k₀ k₁ (((ξ,ζ),(c₀,c₁)),u)
    let F₀ := physicalResidualScheduleInsertion hB strength ε counterterm m hm q σ (coupling strength ε) j f z d A S
    let c := localTransferConstant 2 K*(r^2)⁻¹/(coupling strength ε^2)
    let e := (32*Real.exp 2/δ)*Real.exp (-(a*L))
    let Q₀ := (8+32*Real.exp 2)/δ
    let Q₁ := 8*(a*L)^2/δ
    let env₀ := physicalRawPoissonEnvelope hB strength ε counterterm m hm q σ j f d A S z
      E G.region G.region_measurable (v : ℝ) Q₀ Q₁ L c e
    (∀ x : UnitTorus, (G.χ x ≠ 0 ∨ G.θ x ≠ 0) →
      max (exteriorRadius ss R) (exteriorRadius ss R+max 0 (s.radius.width/2)+2*s.radius.width) < dist x z) →
    (∀ x ∈ Metric.closedBall z (2*s.radius.width), G.χ x = 0 ∧ G.θ x = 0) →
    (∀ t (u : ScreeningLocationMarks (ss.map left)), screeningLocationAllMarksInUnitInterval (ss.map left) u →
      physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta
        ((physicalScreeningPath m hm U (screeningLocationMarkedSteps (ss.map left) u)).operator t)) →
    (∀ t (u : ScreeningLocationMarks (ss.map right)), screeningLocationAllMarksInUnitInterval (ss.map right) u →
      physicalScreeningGapAt m hm s.radius.radius_pos s.radius.delta
        ((physicalScreeningPath m hm V (screeningLocationMarkedSteps (ss.map right) u)).operator t)) →
    ‖∫ u, F₀ (map u) ∂μ₀‖ ≤ ∫ u, env₀ (map u) ∂μ₀ := by
  intro r ss s d U V S ν₀ ν₁ μ₀ map F₀ c e Q₀ Q₁ env₀ hCut hInsert hGap₀ hGap₁
  let tt := ss++[s]
  let g := coupling strength ε
  let k : ℝ≥0 := ⟨|g| * r⁻¹^2,mul_nonneg (abs_nonneg _) (sq_nonneg _)⟩
  let Clip := frozenContourClipped B strength ε ξ ζ d tt
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  have hgAbs : |g| ≤ 1 := (abs_of_pos hg).trans_le hg₁
  have hLoc : LocationCondition z tt R :=
    physicalCountedCoupledSchedule_split_locationCondition k₀ k₁ q c₀ c₁ z A R hA
  have hDeltas : ∀ a ∈ tt, a.radius.delta = δ :=
    physicalCountedCoupledSchedule_split_forall k₀ k₁ q c₀ c₁ z A R (fun q' ↦ q'.delta = δ) hqδ
  have hWidths : ∀ a ∈ tt, a.radius.radius ≤ r :=
    physicalCountedCoupledSchedule_split_forall k₀ k₁ q c₀ c₁ z A R (fun q' ↦ q'.radius ≤ r) hq
  have hCover : ∀ p ∈ tt, Metric.closedBall z (M+p.radius.width/2) ⊆ E :=
    physicalCountedCoupledSchedule_split_forall k₀ k₁ q c₀ c₁ z A R (fun q' ↦ Metric.closedBall z (M+q'.width/2) ⊆ E) hE
  have hScore : ∀ p ∈ tt, localStageScoreFactor p.radius k a L ≤ Q₁*(p.radius.radius/r)^2 := fun p hp ↦
    localStageScoreFactor_le_geometric p.radius (hDeltas p hp) hδ hr hgAbs
  have hTop : (physicalActivationScoreConstant (q (Fin.last n)) k : ℝ)*(8+32*Real.exp 2) ≤ Q₀ :=
    physicalActivationScoreConstant_last_le (q (Fin.last n)) (hqδ _) hδ hgAbs
  have hDrop : ∀ p ∈ tt, (physicalActivationScoreConstant p.radius k : ℝ)*
      (32*Real.exp 2*Real.exp (-(a*L))) ≤ e := fun p hp ↦
    physicalActivationScoreConstant_drop_error_le p.radius (hDeltas p hp) hδ hr (hWidths p hp) hgAbs
  have hGood := ae_frozenContourGood_of_valid_prefix_gaps hB strength ε counterterm m hm
    ξ ζ d ss s v z R hLoc hNoise hGap₀ hGap₁
  have hLocal := norm_actualConditionalInsertion_le_local_real_envelope hB strength ε counterterm ξ ζ
    φ hε T hT κ hκ hκ₀ hMass m hm ss s z R M hLoc hNoise hK hσ hR₁
    (fun p hp ↦ (hDeltas p hp).symm ▸ hδ) hg hg₁ G hD hCut z hInsert hProfile hv j f hf
    ha hL haL (show 0 ≤ e by unfold e; positivity) Clip (measurableSet_frozenContourClipped hB strength ε ξ ζ d tt)
    hDrop hGood
  exact norm_countedResidualInsertion_le_raw_envelope hB strength ε counterterm m hm q hq hσ j f z
    ξ ζ d v k₀ k₁ c₀ c₁ z A R hA hAm hNoise E G.region hEm G.region_measurable a L M c e Q₀ Q₁
    hL.le (by unfold c localTransferConstant; positivity) (show 0 ≤ e by unfold e; positivity)
    (show 0 ≤ Q₀ by unfold Q₀; positivity) (show 0 ≤ Q₁ by unfold Q₁; positivity)
    k hScore hCover hTop hLocal.1 hLocal.2

end
end FixedMass
