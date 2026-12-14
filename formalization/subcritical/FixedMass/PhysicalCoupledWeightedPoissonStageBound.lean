import FixedMass.PhysicalCoupledWeightedPointwisePoisson
import FixedMass.PhysicalCoupledPhaseReindex
import FixedMass.PhysicalCoupledWeightedSpatial
import FixedMass.PhysicalCoupledDiluteRare

/-! Stage estimate for the actual Poisson schedule. The remaining
deterministic inputs are the scale geometry, the pre-stage gap, and
the numerical rare and clipping probabilities. -/

open Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledWeightedPoissonStageBound_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

open PhysicalCoupledLocationStage

set_option maxHeartbeats 5500000 in
theorem norm_physicalWeightedSchedulePhase_lastStep_le_coupled_contour
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (hq : ∀ i, (q i).radius ≤ (q (Fin.last n)).radius)
    {δ : ℝ} (hδ : 0 < δ) (hqδ : ∀ i, (q i).delta = δ)
    {K cut ball outer count entry : ℝ}
    (geometry : ∀ z, Nonempty (PhysicalLocalInsertionGeometry q φ ε z K cut ball outer count entry))
    (hK : 0 ≤ K) (hb : 0 < ball) (hOuter : 0 ≤ outer)
    (Bw a L : ℝ) (hBw : 0 < Bw) (ha : 0 < a) (hL : 0 < L) (haL : 1 ≤ a*L)
    (hWidth : (q (Fin.last n)).width = Bw*(q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8) (hr₁ : (q (Fin.last n)).radius ≤ 1)
    (hg : 0 < coupling strength ε) (hg₁ : coupling strength ε ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2)
    (hf : ∀ i ∈ j, unitTorusL2Conjugation (f i) = f i)
    (ℓ : RealTorusL2) {Mℓ : ℝ} (hMℓ : 0 ≤ Mℓ)
    (hℓ : ∀ᵐ x ∂(volume : Measure UnitTorus), |ℓ x| ≤ Mℓ)
    {pr pc N T₀ err : ℝ} (hpr : 0 ≤ pr) (hpc : 0 ≤ pc) (hN : 0 ≤ N) (hT₀ : 0 ≤ T₀) :
    let b := q (Fin.last n)
    let r := b.radius
    let g := coupling strength ε
    let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    let β (p : Ω) := Complex.exp ((W.evaluate ℓ p : ℂ)*Complex.I)
    let noiseError := 2*(L*r^2)*pr+8*Real.exp (-(L^2/(2*(1+Mℓ^2*(2*max entry ball)^4))))
    let e := (32*Real.exp 2/δ)*Real.exp (-(a*L))
    let Q₀ := (8+32*Real.exp 2)/δ
    let Q₁ := 8*(a*L)^2/δ
    let vMin := (2*(2*ball)^4)⁻¹
    let vMax := ((2*ball)^4)⁻¹
    let H := L/vMin+Q₀+Q₁*(2*N)
    let tail := 2*Real.exp (-(L^2/(2*vMax)))+2*T₀
    let C₀ := 2*(1+10*L*H)*localTransferConstant 2 K/(g^2)
    let J₀ := localTransferConstant 2 K*(r^2)⁻¹/(g^2)
    let U₀ := ((σ^2)⁻¹+r^4)*(∑ i ∈ j, ‖f i‖^2)
    (∀ (z : UnitTorus) (k₀ k₁ : Fin (n+1) → ℕ)
      (loc₀ : ∀ i, Fin (k₀ i) → UnitTorus) (loc₁ : ∀ i, Fin (k₁ i) → UnitTorus)
      (proj : PhysicalCoupledLocationStage → ScreeningLocationStage)
      (hProj : ∀ s, (proj s).radius = s.radius) (η : C(UnitTorus, ℂ)),
      let A := closedBall z (entry*r)
      let R := entry*r+ε*φ.radius
      let ss := (physicalCountedCoupledPrefix k₀ k₁ q loc₀ loc₁ z A R).map proj
      let T := closedBall z (ball*r)
      let d := φ.coordinateProfile hε (localCubeGaussianDirection r T measurableSet_closedBall)
      let U := localizedGaussianScreeningInitial hB strength ε counterterm η d
      ∀ t (u : ScreeningLocationMarks ss), screeningLocationAllMarksInUnitInterval ss u →
        physicalScreeningGapAt m hm b.radius_pos b.delta
          ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t)) →
    (physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).real
      {p | screeningEnergy m hm b V p 0 < 5*b.delta} ≤ pr →
    (∀ z, (physicalScreeningProductLaw P L q).real {p |
      N < physicalScheduleRareCandidateCount m hm U q r (closedBall z (count*r)) p} ≤ T₀) →
    (∀ (z : UnitTorus) (v : ℝ≥0),
      let rate := physicalPrefixDilutedRate q L v
      let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
      let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
      let A := closedBall z (entry*r)
      let ξ (p : (Ω × Ω) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
        φ.sample W ε p.1.1
      let ζ (p : (Ω × Ω) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
        φ.sample (regionalResampledWhiteNoise W W Aᶜ measurableSet_closedBall.compl) ε p.1
      ((P.prod P).prod (M₀.prod M₁)).real {p | clampedPotential B strength ε (ξ p) ≠ rawPotential strength ε (ξ p) ∨
        clampedPotential B strength ε (ζ p) ≠ rawPotential strength ε (ζ p)} ≤ pc) →
    (∀ v : ℝ≥0, 0 < v → v < 1 →
      let rate := physicalPrefixDilutedRate q L v
      let M := 3 * ((8 * Real.exp (vMax/2)) / vMin^2 +
        Q₀^2 + Q₁^2 * (9*(((n+1 : ℕ) : ℝ)*∑ i, ((rate i : ℝ)^2+rate i))))
      (8+4*H)*pc+4*Real.exp (-10*L)*H+(4*Real.exp (-10*L)+20*L*J₀*U₀+4)*
        (Real.sqrt tail*Real.sqrt M) + 24*e*(∑ i, (rate i : ℝ)) ≤ err) →
    ‖physicalWeightedSchedulePhase P m hm U q σ g j f L β -
      physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castSucc) σ g j f L β‖ ≤
      2*((11*(1/(b.width/16)))^4*Real.exp (-((Bw/8)^4*L^2))) +
      (C₀*L^2*r⁻¹^2*pr*(Real.sqrt outer)^4*(σ⁻¹^2+r^4)*(∑ i ∈ j, ‖f i‖^2) +
        L^2*r⁻¹^4*(err+noiseError)) := by
  intro b r g U V β noiseError e Q₀ Q₁ vMin vMax H tail C₀ J₀ U₀ hGap hRare hCount hClip hErr
  let T := φ.sample W ε
  have hT : Measurable T := φ.measurable_sample W ε
  let P' := P.map T
  letI : IsProbabilityMeasure P' := isProbabilityMeasure_map hT.aemeasurable
  let U' := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
  have hU : U'.reindex T hT = U := by apply ScreeningPotentialSection.ext_value_bound <;> rfl
  rw [← hU]
  have hβ : Measurable β := (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)).measurable.comp (W.measurable_evaluate ℓ)
  have hβ₁ (p : Ω) : ‖β p‖ ≤ 1 := by unfold β; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hC₀ : 0 ≤ C₀ := by
    have hMin : 0 < vMin := by unfold vMin; positivity
    have hH : 0 ≤ H := by unfold H Q₀ Q₁; positivity
    unfold C₀ localTransferConstant
    positivity
  apply norm_physicalWeightedClampedSchedulePhase_lastStep_le_of_reference_envelope P T hT β hβ hβ₁
    hB strength ε counterterm m hm q hσ hg j f L Bw hBw hWidth hSmall hOuter hC₀ hpr
  intro v hv₀ hv₁ z
  let rate := physicalPrefixDilutedRate q L v
  obtain ⟨G⟩ := geometry z
  have hWP : 0 ≤ b.width := hWidth.symm ▸ (mul_nonneg hBw.le b.radius_pos.le)
  have hRare' :
      (P.prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i))).real {p |
        physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) b z
          (φ.sample W ε p.1,fun i ↦ p.2 i.castSucc) < 5*b.delta} ≤ pr :=
    (measureReal_physicalClampedScheduleEnergy_dilute_eq_at_origin φ W hB hε strength counterterm m L hm q v z).trans_le hRare
  have hCount' := (measureReal_physicalScheduleRareCandidateCount_dilute_map_noise_le P T hT m hm U'
    q L r N (closedBall z (count*r)) measurableSet_closedBall hv₁.le).trans (hU.symm ▸ hCount z)
  have hPoint := norm_physicalClampedScheduleInsertion_weighted_le_local_energy φ W hε rate hB strength counterterm
    m hm q hq hδ hqδ z G hK hb hWP a L ha hL haL hr₁ hg hg₁ hσ j f hf ℓ hMℓ hℓ hpr hpc hN hT₀
    (hGap z) hRare' hCount' (hClip z v)
  have hFactor : 2*(1+10*L*H)*J₀*pr = C₀*(r^2)⁻¹*pr := by unfold C₀ J₀; ring
  let M := 3 * ((8 * Real.exp (vMax/2)) / vMin^2 +
    Q₀^2 + Q₁^2 * (9*(((n+1 : ℕ) : ℝ)*∑ i, ((rate i : ℝ)^2+rate i))))
  let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
  let P₀ := P'.prod M₁
  let u (i : J) := physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i)
  let lag := measurableSet_unitGaugeCube (0 : UnitTorus) r outer
  let Ref := ∑ i ∈ j, ((∫ p, localTorusEnergy lag z (u i p) ∂P₀) + r^4*localTorusEnergy lag z (f i))
  let error := (8+4*H)*pc+4*Real.exp (-10*L)*H+(4*Real.exp (-10*L)+20*L*J₀*U₀+4)*
    (Real.sqrt tail*Real.sqrt M) + 24*e*(∑ i, (rate i : ℝ))
  change _ ≤ C₀*(r^2)⁻¹*pr*Ref+(err+noiseError)
  have hPointFlat : ‖∫ p, β p.1 * physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f z (T p.1,p.2) ∂P.prod M₁‖ ≤
      2*(1+10*L*H)*J₀*pr*Ref+(8+4*H)*pc+4*Real.exp (-10*L)*H+
        (4*Real.exp (-10*L)+20*L*J₀*U₀+4)*(Real.sqrt tail*Real.sqrt M)+24*e*(∑ i, (rate i : ℝ))+noiseError := hPoint
  have hPoint' : ‖∫ p, β p.1 * physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f z (T p.1,p.2) ∂P.prod M₁‖ ≤
      2*(1+10*L*H)*J₀*pr*Ref+(error+noiseError) := hPointFlat.trans_eq (by unfold error; ring)
  have hError : error ≤ err := hErr v hv₀ hv₁
  rw [← hFactor]
  exact hPoint'.trans (add_le_add_left (add_le_add_right hError noiseError) _)

end
end FixedMass
