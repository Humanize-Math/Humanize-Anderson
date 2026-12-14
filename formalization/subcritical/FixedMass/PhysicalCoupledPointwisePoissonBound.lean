import FixedMass.PhysicalCoupledNominalContour
import FixedMass.PhysicalCoupledStageGeometry
import FixedMass.PhysicalCoupledReferenceMean
import FixedMass.PhysicalCoupledResidualFactor
import FixedMass.PhysicalCoupledResidualClipping
import FixedMass.PhysicalCoupledResidualException
import FixedMass.PhysicalCoupledRawEnvelopeBudget

/-! The local Mecke integrand is controlled by the original resolvent
energy times the single-point rare probability and explicit tail terms. -/

open Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledPointwisePoissonBound_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

open PhysicalCoupledLocationStage

set_option maxHeartbeats 4800000 in
theorem integral_physicalCoupledPoissonEnvelope_le_local_energy
    {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (rate : Fin (n+1) → ℝ≥0)
    {B : ℝ} (hB : 0 ≤ B) (strength counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (hq : ∀ i, (q i).radius ≤ (q (Fin.last n)).radius)
    {δ : ℝ} (hδ : 0 < δ)
    (z : UnitTorus) {K cut ball outer count entry : ℝ}
    (G : PhysicalLocalInsertionGeometry q φ ε z K cut ball outer count entry)
    (hK : 0 ≤ K) (hb : 0 < ball) (hWidth : 0 ≤ (q (Fin.last n)).width)
    (a L : ℝ) (hL : 0 < L)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2)
    {pr pc N T₀ : ℝ} (hpr : 0 ≤ pr) (hpc : 0 ≤ pc) (hN : 0 ≤ N) (hT₀ : 0 ≤ T₀) :
    let r := (q (Fin.last n)).radius
    let g := coupling strength ε
    let A := closedBall z (entry*r)
    let T := closedBall z (ball*r)
    let E := closedBall z (count*r)
    let R₀ := entry*r
    let R := R₀+ε*φ.radius
    let S (i : Fin (n+1)) := closedBall z (physicalCoupledStageRegionRadius R q i)
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T measurableSet_closedBall)
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let P₀ := (P.map (φ.sample W ε)).prod M₁
    let F := physicalScheduleRareCandidateCount m hm
      (clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id) q r E
    let ξ (p : (Ω × Ξ) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
      φ.sample W ε p.1.1
    let ζ (p : (Ω × Ξ) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
      φ.sample (regionalResampledWhiteNoise W V Aᶜ measurableSet_closedBall.compl) ε p.1
    let c := localTransferConstant 2 K*(r^2)⁻¹/(g^2)
    let e := (32*Real.exp 2/δ)*Real.exp (-(a*L))
    let Q₀ := (8+32*Real.exp 2)/δ
    let Q₁ := 8*(a*L)^2/δ
    let vMin := (2*(2*ball)^4)⁻¹
    let vMax := ((2*ball)^4)⁻¹
    let H := L/vMin+Q₀+Q₁*(2*N)
    let M := 3 * ((8 * Real.exp (vMax/2)) / vMin^2 + Q₀^2 + Q₁^2 * (9*(((n+1 : ℕ) : ℝ)*∑ i, ((rate i : ℝ)^2+rate i))))
    let tail := 2*Real.exp (-(L^2/(2*vMax)))+2*T₀
    let u (i : J) := physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i)
    let lag := measurableSet_unitGaugeCube (0 : UnitTorus) r outer
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T measurableSet_closedBall measurableSet_closedBall
    let C := pairedLocalCubeGaussianDirection r A T measurableSet_closedBall measurableSet_closedBall
    let v := ((‖C‖^2)⁻¹).toNNReal
    let P' := (P.prod Q).map U
    let μ := (P'.prod (gaussianReal 0 v)).prod (M₀.prod M₁)
    let env := physicalRawPoissonEnvelope hB strength ε counterterm m hm q σ j f d A S z E
      G.G.region G.G.region_measurable (v : ℝ) Q₀ Q₁ L c e
    (Q.prod M₁).real {p | physicalClampedScheduleEnergy hB strength ε counterterm m hm
      (q ∘ Fin.castSucc) (q (Fin.last n)) z (φ.sample V ε p.1,fun i ↦ p.2 i.castSucc) < 5*(q (Fin.last n)).delta} ≤ pr →
    P₀.real {p | N < F p} ≤ T₀ →
    ((P.prod Q).prod (M₀.prod M₁)).real {p |
      clampedPotential B strength ε (ξ p) ≠ rawPotential strength ε (ξ p) ∨
      clampedPotential B strength ε (ζ p) ≠ rawPotential strength ε (ζ p)} ≤ pc →
    (∫ p, env p ∂μ) ≤
      2*(1+10*L*H)*c*pr*(∑ i ∈ j, ((∫ p, localTorusEnergy lag z (u i p) ∂P₀) +
        r^4*localTorusEnergy lag z (f i)))+
      (8+4*H)*pc+4*Real.exp (-10*L)*H+(4*Real.exp (-10*L)+20*L*c*
        (((σ^2)⁻¹+r^4)*(∑ i ∈ j, ‖f i‖^2))+4)*(Real.sqrt tail*Real.sqrt M) +
        24*e*(∑ i, (rate i : ℝ)) := by
  intro r g A T E R₀ R S d M₀ M₁ P₀ F ξ ζ c e Q₀ Q₁ vMin vMax H M tail u lag U C v P' μ env hRare hTail hClip
  let Rare := physicalResidualInsertedRare hB strength ε counterterm m hm q d A S z
  let Clip := physicalResidualClipped B strength ε d A S
  let Ref := physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d G.G.region G.G.region_measurable
  let Score := physicalResidualGeometricScore hB strength ε counterterm m hm q r (v : ℝ) Q₀ Q₁ d A S E
  let Ex := poissonContourScoreExceptional
    (fun p : PhysicalResidualScheduleInput (n+1) ↦ p.1.2) (F ∘ physicalResidualOriginalSample d)
    (F ∘ physicalResidualReplacementSample d A S) L N
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  letI : IsProbabilityMeasure P' := isProbabilityMeasure_map
    (measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A T measurableSet_closedBall measurableSet_closedBall).aemeasurable
  have hVar : vMin ≤ (v : ℝ) ∧ (v : ℝ) ≤ vMax := G.variance
  have hMin : 0 < vMin := by unfold vMin; positivity
  have hVP : 0 < (v : ℝ) := hMin.trans_le hVar.1
  have hv : v ≠ 0 := fun h ↦ hVP.ne' (by simp [h])
  have hS (i : Fin (n+1)) : MeasurableSet (S i) := measurableSet_closedBall
  have hA : MeasurableSet A := measurableSet_closedBall
  have hT : MeasurableSet T := measurableSet_closedBall
  have hE : MeasurableSet E := measurableSet_closedBall
  have hVol : 0 < (volume : Measure UnitTorus).real T := G.ball_vol
  have hQ₀ : 0 ≤ Q₀ := by unfold Q₀; positivity
  have hQ₁ : 0 ≤ Q₁ := by unfold Q₁; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hc : 0 ≤ c := by unfold c localTransferConstant; positivity
  have hEx := physicalResidual_exception_tail_of_nominal φ W V hε hr A T hA hT hVol rate S hS
    hB strength counterterm m hm q E hE hL.le N vMax T₀ hVP hVar.2 hTail
  have hScore (p : PhysicalResidualScheduleInput (n+1)) (hp : p ∉ Ex) : Score p ≤ H :=
    (hEx.2.2 hQ₁ p hp).trans (by unfold H; gcongr; exact hVar.1)
  have hMoment : (∫ p, Score p^2 ∂μ) ≤ M :=
    (integral_sq_physicalResidualGeometricScore_le P' v rate hB strength ε counterterm m hm q hr hq hQ₀ hQ₁
      d A S hA hS E hE).trans (by unfold M; gcongr <;> first | exact hVar.1 | exact hVar.2)
  have hBudget := integral_physicalRawPoissonEnvelope_le P' rate hB strength ε counterterm m hm q hq hσ
    j f d A S hA hS z E G.G.region hE G.G.region_measurable v (e := e) hQ₀ hQ₁ hL.le hc hH hM hEx.1 hScore hMoment
  have hRare' : μ.real Rare ≤ pr := (measureReal_physicalResidual_insertedRare φ W V hε q A T hA hT hVol
    rate S hS hB strength counterterm m hm z hWidth G.rare_reach).trans_le hRare
  have hClip' : μ.real Clip ≤ pc := (measureReal_physicalResidualClipped_eq_raw φ W V hε hr A T hA hT hVol
    rate S hS hB strength).trans_le hClip
  have hFactor : (∫ p, Rare.indicator Ref p ∂μ) = μ.real Rare*(∫ p, Ref p ∂μ) :=
    integral_physicalResidual_rare_reference_factor φ W V hε q A T hA hT hVol rate S hS hB strength counterterm
      m hm hσ j f G.G.region G.G.region_measurable z hWidth G.rare_reach
  have hRef : (∫ p, Ref p ∂μ) =
      ∑ i ∈ j, ((∫ p, localTorusEnergy lag z (u i p) ∂P₀) + r^4*localTorusEnergy lag z (f i)) := by
    have hChange (E₀ E₁ : Set UnitTorus) (h : E₀ = E₁) (hE₀ : MeasurableSet E₀) (hE₁ : MeasurableSet E₁) :
        physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d E₀ hE₀ =
          physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d E₁ hE₁ := by
      subst E₁
      rfl
    change (∫ p, physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d G.G.region G.G.region_measurable p ∂μ) = _
    rw [hChange _ _ G.G_region _ (measurableSet_unitGaugeCube z r outer)]
    exact integral_physicalResidualReferenceEnergy_eq_original φ W V hε q A T hA hT hVol rate hB strength counterterm
      m hm hσ j f outer z
  have hRef₀ : 0 ≤ ∫ p, Ref p ∂μ := integral_nonneg fun p ↦
    (physicalResidualReferenceEnergy_bounds hB strength ε counterterm m hm q hσ j f d G.G.region G.G.region_measurable p).1
  have hRareRef : (∫ p, Rare.indicator Ref p ∂μ) ≤ pr*(∫ p, Ref p ∂μ) := by
    rw [hFactor]
    exact mul_le_mul_of_nonneg_right hRare' hRef₀
  rw [hRef] at hRareRef
  have hTail' : μ.real Ex ≤ tail := hEx.2.1
  let bound := ∑ i ∈ j, ((∫ p, localTorusEnergy lag z (u i p) ∂P₀) + r^4*localTorusEnergy lag z (f i))
  let Href := ((σ^2)⁻¹+r^4)*(∑ i ∈ j, ‖f i‖^2)
  let Φ := 4*Real.exp (-10*L)+20*L*c*Href+4
  let last := 24*e*(∑ i, (rate i : ℝ))
  have hRareBound : 2*(1+10*L*H)*c*(∫ p, Rare.indicator Ref p ∂μ) ≤
      2*(1+10*L*H)*c*pr*bound :=
    (mul_le_mul_of_nonneg_left hRareRef (by positivity)).trans_eq (by ring)
  have hClipBound : (8+4*H)*μ.real Clip ≤ (8+4*H)*pc :=
    mul_le_mul_of_nonneg_left hClip' (by positivity)
  have hTailBound : Φ*(Real.sqrt (μ.real Ex)*Real.sqrt M) ≤ Φ*(Real.sqrt tail*Real.sqrt M) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hTail') (Real.sqrt_nonneg _))
      (by unfold Φ Href; positivity)
  have hCombine := add_le_add_right
    (add_le_add (add_le_add_right (add_le_add hRareBound hClipBound) (4*Real.exp (-10*L)*H)) hTailBound) last
  exact hBudget.trans hCombine

set_option maxHeartbeats 4800000 in
theorem norm_physicalClampedScheduleInsertion_integral_le_local_energy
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
    (hK : 0 ≤ K) (hb : 0 < ball) (hWidth : 0 ≤ (q (Fin.last n)).width)
    (a L : ℝ) (ha : 0 < a) (hL : 0 < L) (haL : 1 ≤ a*L)
    (hr₁ : (q (Fin.last n)).radius ≤ 1) (hg : 0 < coupling strength ε) (hg₁ : coupling strength ε ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2)
    (hf : ∀ i ∈ j, unitTorusL2Conjugation (f i) = f i)
    {pr pc N T₀ : ℝ} (hpr : 0 ≤ pr) (hpc : 0 ≤ pc) (hN : 0 ≤ N) (hT₀ : 0 ≤ T₀) :
    let r := (q (Fin.last n)).radius
    let g := coupling strength ε
    let A := closedBall z (entry*r)
    let T := closedBall z (ball*r)
    let E := closedBall z (count*r)
    let R₀ := entry*r
    let R := R₀+ε*φ.radius
    let S (i : Fin (n+1)) := closedBall z (physicalCoupledStageRegionRadius R q i)
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T measurableSet_closedBall)
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let P₀ := (P.map (φ.sample W ε)).prod M₁
    let F := physicalScheduleRareCandidateCount m hm
      (clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id) q r E
    let ξ (p : (Ω × Ξ) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
      φ.sample W ε p.1.1
    let ζ (p : (Ω × Ξ) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
      φ.sample (regionalResampledWhiteNoise W V Aᶜ measurableSet_closedBall.compl) ε p.1
    let c := localTransferConstant 2 K*(r^2)⁻¹/(g^2)
    let e := (32*Real.exp 2/δ)*Real.exp (-(a*L))
    let Q₀ := (8+32*Real.exp 2)/δ
    let Q₁ := 8*(a*L)^2/δ
    let vMin := (2*(2*ball)^4)⁻¹
    let vMax := ((2*ball)^4)⁻¹
    let H := L/vMin+Q₀+Q₁*(2*N)
    let M := 3 * ((8 * Real.exp (vMax/2)) / vMin^2 + Q₀^2 + Q₁^2 * (9*(((n+1 : ℕ) : ℝ)*∑ i, ((rate i : ℝ)^2+rate i))))
    let tail := 2*Real.exp (-(L^2/(2*vMax)))+2*T₀
    let u (i : J) := physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i)
    let lag := measurableSet_unitGaugeCube (0 : UnitTorus) r outer
    (∀ (k₀ k₁ : Fin (n+1) → ℕ) (loc₀ : ∀ i, Fin (k₀ i) → UnitTorus) (loc₁ : ∀ i, Fin (k₁ i) → UnitTorus)
      (proj : PhysicalCoupledLocationStage → ScreeningLocationStage)
      (hProj : ∀ s, (proj s).radius = s.radius) (η : C(UnitTorus, ℂ)),
      let ss := (physicalCountedCoupledPrefix k₀ k₁ q loc₀ loc₁ z A R).map proj
      let U := localizedGaussianScreeningInitial hB strength ε counterterm η d
      ∀ t (u : ScreeningLocationMarks ss), screeningLocationAllMarksInUnitInterval ss u →
        physicalScreeningGapAt m hm (q (Fin.last n)).radius_pos (q (Fin.last n)).delta
          ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t)) →
    (Q.prod M₁).real {p | physicalClampedScheduleEnergy hB strength ε counterterm m hm
      (q ∘ Fin.castSucc) (q (Fin.last n)) z (φ.sample V ε p.1,fun i ↦ p.2 i.castSucc) < 5*(q (Fin.last n)).delta} ≤ pr →
    P₀.real {p | N < F p} ≤ T₀ →
    ((P.prod Q).prod (M₀.prod M₁)).real {p |
      clampedPotential B strength ε (ξ p) ≠ rawPotential strength ε (ξ p) ∨
      clampedPotential B strength ε (ζ p) ≠ rawPotential strength ε (ζ p)} ≤ pc →
    ‖∫ p, physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f z p ∂P₀‖ ≤
      2*(1+10*L*H)*c*pr*(∑ i ∈ j, ((∫ p, localTorusEnergy lag z (u i p) ∂P₀) +
        r^4*localTorusEnergy lag z (f i)))+
      (8+4*H)*pc+4*Real.exp (-10*L)*H+(4*Real.exp (-10*L)+20*L*c*
        (((σ^2)⁻¹+r^4)*(∑ i ∈ j, ‖f i‖^2))+4)*(Real.sqrt tail*Real.sqrt M) +
        24*e*(∑ i, (rate i : ℝ)) := by
  intro r g A T E R₀ R S d M₀ M₁ P₀ F ξ ζ c e Q₀ Q₁ vMin vMax H M tail u lag hGap hRare hTail hClip
  let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T measurableSet_closedBall measurableSet_closedBall
  let C := pairedLocalCubeGaussianDirection r A T measurableSet_closedBall measurableSet_closedBall
  let v := ((‖C‖^2)⁻¹).toNNReal
  let P' := (P.prod Q).map U
  let μ := (P'.prod (gaussianReal 0 v)).prod (M₀.prod M₁)
  letI : IsProbabilityMeasure P' := isProbabilityMeasure_map
    (measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A T measurableSet_closedBall measurableSet_closedBall).aemeasurable
  have hA : MeasurableSet A := measurableSet_closedBall
  have hT : MeasurableSet T := measurableSet_closedBall
  have hE : MeasurableSet E := measurableSet_closedBall
  have hVol : 0 < (volume : Measure UnitTorus).real T := G.ball_vol
  have hVar : (2*(2*ball)^4)⁻¹ ≤ (v : ℝ) := G.variance.1
  have hv : v ≠ 0 := fun h ↦ ((show 0 < (2*(2*ball)^4)⁻¹ by positivity).trans_le hVar).ne' (by simp [h])
  have hBound := norm_nominalPhysicalInsertion_le_raw_contour φ W V hε rate hB strength counterterm m hm q hq hδ hqδ
    z A T hA hT R₀ (Subset.rfl) hVol G.κ G.κ_eq G.κ_nonneg G.κ_mass hK G.G G.G_damping E hE
    (r*Real.sqrt outer/2) a L ha hL haL G.profile_off G.count_region hr₁ hg hg₁ hσ j f hf
    hv G.cutoff_at_inserted G.cutoff_at_prefix hGap
  exact hBound.trans (integral_physicalCoupledPoissonEnvelope_le_local_energy φ W V hε rate hB strength
    counterterm m hm q hq hδ z G hK hb hWidth a L hL hσ j f hpr hpc hN hT₀ hRare hTail hClip)

end
end FixedMass
