import FixedMass.PhysicalCoupledWeightedNominalEnvelope
import FixedMass.PhysicalCoupledCountedLocalContour
import FixedMass.PhysicalCoupledStageGeometry

/-! The retained mixed white-noise phase does not enlarge the
quantitative contour envelope. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledWeightedContour_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

open PhysicalCoupledLocationStage

set_option maxHeartbeats 2600000 in
theorem norm_nominalPhysicalInsertion_retainedProbe_le_raw_contour
    {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (rate : Fin (n+1) → ℝ≥0)
    {B : ℝ} (hB : 0 ≤ B) (strength counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (hq : ∀ i, (q i).radius ≤ (q (Fin.last n)).radius)
    {δ : ℝ} (hδ : 0 < δ) (hqδ : ∀ i, (q i).delta = δ)
    (z : UnitTorus) {K cut ball outer count entry : ℝ}
    (G : PhysicalLocalInsertionGeometry q φ ε z K cut ball outer count entry)
    (hK : 0 ≤ K) (hb : 0 < ball) (a L : ℝ) (ha : 0 < a) (hL : 0 < L) (haL : 1 ≤ a*L)
    (hR₁ : (q (Fin.last n)).radius ≤ 1) (hg : 0 < coupling strength ε) (hg₁ : coupling strength ε ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2)
    (hf : ∀ i ∈ j, unitTorusL2Conjugation (f i) = f i) (ℓ : RealTorusL2) :
    let r := (q (Fin.last n)).radius
    let g := coupling strength ε
    let A := closedBall z (entry*r)
    let T := closedBall z (ball*r)
    let E := closedBall z (count*r)
    let R₀ := entry*r
    let R := R₀+ε*φ.radius
    let S (i : Fin (n+1)) := closedBall z (physicalCoupledStageRegionRadius R q i)
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T measurableSet_closedBall measurableSet_closedBall
    let C := pairedLocalCubeGaussianDirection r A T measurableSet_closedBall measurableSet_closedBall
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T measurableSet_closedBall)
    let ℓ₀ := whiteNoiseRegionalTest (A∪T)ᶜ (measurableSet_closedBall.union measurableSet_closedBall).compl ℓ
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
      G.G.region G.G.region_measurable (v : ℝ) Q₀ Q₁ L c e
    (∀ (k₀ k₁ : Fin (n+1) → ℕ) (loc₀ : ∀ i, Fin (k₀ i) → UnitTorus) (loc₁ : ∀ i, Fin (k₁ i) → UnitTorus)
      (proj : PhysicalCoupledLocationStage → ScreeningLocationStage)
      (hProj : ∀ s, (proj s).radius = s.radius) (ξ : C(UnitTorus, ℂ)),
      let ss := (physicalCountedCoupledPrefix k₀ k₁ q loc₀ loc₁ z A R).map proj
      let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
      ∀ t (u : ScreeningLocationMarks ss), screeningLocationAllMarksInUnitInterval ss u →
        physicalScreeningGapAt m hm (q (Fin.last n)).radius_pos (q (Fin.last n)).delta
          ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t)) →
    ‖∫ p, Complex.exp ((W.evaluate ℓ₀ p.1 : ℂ)*Complex.I)*
        physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f z (φ.sample W ε p.1,p.2)
      ∂P.prod M₁‖ ≤ ∫ p, env p ∂μ := by
  intro r g A T E R₀ R S U C d ℓ₀ v P₀ P₁ M₀ M₁ μ c e Q₀ Q₁ env hGap
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  have hAS : A ⊆ Metric.closedBall z R := Metric.closedBall_subset_closedBall
    (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg))
  have hS (i : Fin (n+1)) : MeasurableSet (S i) := measurableSet_closedBall
  have hA : MeasurableSet A := measurableSet_closedBall
  have hT : MeasurableSet T := measurableSet_closedBall
  have hE : MeasurableSet E := measurableSet_closedBall
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_map
    (measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT).aemeasurable
  have hInt : Integrable env μ := integrable_physicalRawPoissonEnvelope P₀ rate hB strength ε counterterm m hm q hq hσ
    j f d A S hA hS z E G.G.region hE G.G.region_measurable v
    (show 0 ≤ Q₀ by unfold Q₀; positivity) (show 0 ≤ Q₁ by unfold Q₁; positivity) L c e
  have hExterior := ae_pairedLocalCubeMollifiedRemainderLaw_eq_exterior φ W V hε r A T hA hT z R₀ (Subset.rfl)
  have hVar : (2*(2*ball)^4)⁻¹ ≤ (v : ℝ) := G.variance.1
  have hv : v ≠ 0 := fun h ↦ ((show 0 < (2*(2*ball)^4)⁻¹ by positivity).trans_le hVar).ne' (by simp [h])
  apply norm_nominalPhysicalInsertion_retainedProbe_le_rawEnvelope φ W V hε hr A T hA hT G.ball_vol rate S hS
    hB strength counterterm m hm q hσ hg j f z ℓ env hInt
  intro k₀ k₁ hProb
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hExterior] with p hp
  exact norm_countedResidualInsertion_le_physical_contour hB strength ε counterterm m hm q hq hδ hqδ
    hσ j f hf p.1.1 p.1.2 v hv k₀ k₁ p.2.1 p.2.2 z A R hAS hA hp
    φ hε T hT G.κ G.κ_eq G.κ_nonneg G.κ_mass hK G.G G.G_damping E hE (r*Real.sqrt outer/2) a L ha hL haL
    G.profile_off G.count_region hR₁ hg hg₁ (G.cutoff_at_prefix k₀ k₁ p.2.1 p.2.2) G.cutoff_at_inserted
    (hGap k₀ k₁ p.2.1 p.2.2 left (fun _ ↦ rfl) p.1.1)
    (hGap k₀ k₁ p.2.1 p.2.2 right (fun _ ↦ rfl) p.1.2)

end
end FixedMass
