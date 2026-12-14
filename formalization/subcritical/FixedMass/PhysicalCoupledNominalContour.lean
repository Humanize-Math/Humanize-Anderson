import FixedMass.PhysicalCoupledCountedLocalContour

/-! Average the actual conditional contour over the centre and count
laws to obtain an unconditional Mecke insertion bound. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledNominalContour_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

open PhysicalCoupledLocationStage

set_option maxHeartbeats 4500000 in
theorem norm_nominalPhysicalInsertion_le_raw_contour
    {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (rate : Fin (n+1) → ℝ≥0)
    {B : ℝ} (hB : 0 ≤ B) (strength counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (hq : ∀ i, (q i).radius ≤ (q (Fin.last n)).radius)
    {δ : ℝ} (hδ : 0 < δ) (hqδ : ∀ i, (q i).delta = δ)
    (z : UnitTorus) (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T) (R₀ : ℝ)
    (hAR : A ⊆ Metric.closedBall z R₀) (hVol : 0 < (volume : Measure UnitTorus).real T)
    (κ : C(UnitTorus, ℝ)) (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    {K : ℝ} (hK : 0 ≤ K) (G : LocalTransferGeometry (q (Fin.last n)).radius K)
    (hD : G.d = unitTorusMollifiedIndicator κ T hT)
    (E : Set UnitTorus) (hE : MeasurableSet E) (M a L : ℝ) (ha : 0 < a) (hL : 0 < L) (haL : 1 ≤ a*L)
    (hProfile : ∀ x, M < dist x z → G.d x = 0)
    (hCover : ∀ i, Metric.closedBall z (M+(q i).width/2) ⊆ E)
    (hR₁ : (q (Fin.last n)).radius ≤ 1) (hg : 0 < coupling strength ε) (hg₁ : coupling strength ε ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2)
    (hf : ∀ i ∈ j, unitTorusL2Conjugation (f i) = f i) :
    let r := (q (Fin.last n)).radius
    let g := coupling strength ε
    let R := R₀+ε*φ.radius
    let S (i : Fin (n+1)) := Metric.closedBall z (physicalCoupledStageRegionRadius R q i)
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let C := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let v := ((‖C‖^2)⁻¹).toNNReal
    let P₀ := (P.prod Q).map U
    let P₁ := gaussianReal 0 v
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (P₀.prod P₁).prod (M₀.prod M₁)
    let c := localTransferConstant 2 K*(r^2)⁻¹/(g^2)
    let e := (32*Real.exp 2/δ)*Real.exp (-(a*L))
    let Q₀ := (8+32*Real.exp 2)/δ
    let Q₁ := 8*(a*L)^2/δ
    let env := physicalRawPoissonEnvelope hB strength ε counterterm m hm q σ j f d A S z E
      G.region G.region_measurable (v : ℝ) Q₀ Q₁ L c e
    v ≠ 0 →
    (∀ x ∈ Metric.closedBall z (2*(q (Fin.last n)).width), G.χ x = 0 ∧ G.θ x = 0) →
    (∀ (k₀ k₁ : Fin (n+1) → ℕ) (loc₀ : ∀ i, Fin (k₀ i) → UnitTorus) (loc₁ : ∀ i, Fin (k₁ i) → UnitTorus),
      let ss := physicalCountedCoupledPrefix k₀ k₁ q loc₀ loc₁ z A R
      let s := physicalCountedCoupledLast k₀ k₁ q loc₀ loc₁ z A R
      ∀ x : UnitTorus, (G.χ x ≠ 0 ∨ G.θ x ≠ 0) →
        max (exteriorRadius ss R) (exteriorRadius ss R+max 0 (s.radius.width/2)+2*s.radius.width) < dist x z) →
    (∀ (k₀ k₁ : Fin (n+1) → ℕ) (loc₀ : ∀ i, Fin (k₀ i) → UnitTorus) (loc₁ : ∀ i, Fin (k₁ i) → UnitTorus)
      (proj : PhysicalCoupledLocationStage → ScreeningLocationStage)
      (hProj : ∀ s, (proj s).radius = s.radius) (ξ : C(UnitTorus, ℂ)),
      let ss := (physicalCountedCoupledPrefix k₀ k₁ q loc₀ loc₁ z A R).map proj
      let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
      ∀ t (u : ScreeningLocationMarks ss), screeningLocationAllMarksInUnitInterval ss u →
        physicalScreeningGapAt m hm (q (Fin.last n)).radius_pos (q (Fin.last n)).delta
          ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t)) →
    ‖∫ p, physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f z p
      ∂(P.map (φ.sample W ε)).prod M₁‖ ≤ ∫ p, env p ∂μ := by
  intro r g R S U C d v P₀ P₁ M₀ M₁ μ c e Q₀ Q₁ env hv hInsert hCut hGap
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  have hAS : A ⊆ Metric.closedBall z R := hAR.trans (Metric.closedBall_subset_closedBall
    (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg)))
  have hS (i : Fin (n+1)) : MeasurableSet (S i) := measurableSet_closedBall
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_map
    (measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT).aemeasurable
  have hInt : Integrable env μ := integrable_physicalRawPoissonEnvelope P₀ rate hB strength ε counterterm m hm q hq hσ
    j f d A S hA hS z E G.region hE G.region_measurable v
    (show 0 ≤ Q₀ by unfold Q₀; positivity) (show 0 ≤ Q₁ by unfold Q₁; positivity) L c e
  have hExterior := ae_pairedLocalCubeMollifiedRemainderLaw_eq_exterior φ W V hε r A T hA hT z R₀ hAR
  apply norm_nominalPhysicalInsertion_le_integral_rawEnvelope φ W V hε hr A T hA hT hVol rate S hS
    hB strength counterterm m hm q hσ hg j f z env hInt
  intro k₀ k₁ hProb
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hExterior] with p hp
  exact norm_countedResidualInsertion_le_physical_contour hB strength ε counterterm m hm q hq hδ hqδ
    hσ j f hf p.1.1 p.1.2 v hv k₀ k₁ p.2.1 p.2.2 z A R hAS hA hp
    φ hε T hT κ hκ hκ₀ hMass hK G hD E hE M a L ha hL haL hProfile hCover hR₁ hg hg₁
    (hCut k₀ k₁ p.2.1 p.2.2) hInsert
    (hGap k₀ k₁ p.2.1 p.2.2 left (fun _ ↦ rfl) p.1.1)
    (hGap k₀ k₁ p.2.1 p.2.2 right (fun _ ↦ rfl) p.1.2)

end
end FixedMass
