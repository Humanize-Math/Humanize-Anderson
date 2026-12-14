import FixedMass.PhysicalCoupledPointwisePoissonBound
import FixedMass.PhysicalCoupledWeightedContour
import FixedMass.PhysicalCoupledWeightedPhaseError

/-! The local Mecke integrand with the unmodified linear white-noise
phase has the same energy bound plus its local omission error. -/

open Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledWeightedPointwisePoisson_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

open PhysicalCoupledLocationStage

set_option maxHeartbeats 4800000 in
theorem norm_physicalClampedScheduleInsertion_weighted_le_local_energy
    {Ω J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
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
    (ℓ : RealTorusL2) {Mℓ : ℝ} (hMℓ : 0 ≤ Mℓ)
    (hℓ : ∀ᵐ x ∂(volume : Measure UnitTorus), |ℓ x| ≤ Mℓ)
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
    let ξ (p : (Ω × Ω) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
      φ.sample W ε p.1.1
    let ζ (p : (Ω × Ω) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
      φ.sample (regionalResampledWhiteNoise W W Aᶜ measurableSet_closedBall.compl) ε p.1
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
    (P.prod M₁).real {p | physicalClampedScheduleEnergy hB strength ε counterterm m hm
      (q ∘ Fin.castSucc) (q (Fin.last n)) z (φ.sample W ε p.1,fun i ↦ p.2 i.castSucc) < 5*(q (Fin.last n)).delta} ≤ pr →
    P₀.real {p | N < F p} ≤ T₀ →
    ((P.prod P).prod (M₀.prod M₁)).real {p |
      clampedPotential B strength ε (ξ p) ≠ rawPotential strength ε (ξ p) ∨
      clampedPotential B strength ε (ζ p) ≠ rawPotential strength ε (ζ p)} ≤ pc →
    ‖∫ p, Complex.exp ((W.evaluate ℓ p.1 : ℂ)*Complex.I)*
      physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f z (φ.sample W ε p.1,p.2)
      ∂P.prod M₁‖ ≤
      2*(1+10*L*H)*c*pr*(∑ i ∈ j, ((∫ p, localTorusEnergy lag z (u i p) ∂P₀) +
        r^4*localTorusEnergy lag z (f i)))+
      (8+4*H)*pc+4*Real.exp (-10*L)*H+(4*Real.exp (-10*L)+20*L*c*
        (((σ^2)⁻¹+r^4)*(∑ i ∈ j, ‖f i‖^2))+4)*(Real.sqrt tail*Real.sqrt M) +
        24*e*(∑ i, (rate i : ℝ))+
        (2*(L*r^2)*pr+8*Real.exp (-(L^2/(2*(1+Mℓ^2*(2*max entry ball)^4))))) := by
  intro r g A T E R₀ R S d M₀ M₁ P₀ F ξ ζ c e Q₀ Q₁ vMin vMax H M tail u lag hGap hRare hTail hClip
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  let V₀ := 1+Mℓ^2*(2*max entry ball)^4
  have hVar₀ := whiteNoiseRegionalTest_two_closedBall_norm_sq_le z (entry := entry) hr hb.le hMℓ ℓ hℓ
  have hVar : ‖whiteNoiseRegionalTest (A∪T) (measurableSet_closedBall.union measurableSet_closedBall) ℓ‖^2 ≤
      V₀*r^4 := hVar₀.trans (mul_le_mul_of_nonneg_right (by unfold V₀; linarith) (pow_nonneg hr.le _))
  have hEq : (L*r^2)^2/(2*(V₀*r^4)) = L^2/(2*V₀) := by
    have hV₀ : 0 < V₀ := by unfold V₀; positivity
    field_simp [hr.ne',hV₀.ne'] <;> ring
  have hOmit := norm_physicalClampedInsertion_drop_regional_probe_le φ W (ε := ε) rate A T
    measurableSet_closedBall measurableSet_closedBall ℓ hB strength counterterm m hm q
    (by rw [hqδ]; exact hδ) hσ hg j f z (by positivity : 0 ≤ L*r^2) hVar hpr hRare
  rw [hEq] at hOmit
  have hContour := norm_nominalPhysicalInsertion_retainedProbe_le_raw_contour φ W W hε rate hB
    strength counterterm m hm q hq hδ hqδ z G hK hb a L ha hL haL hr₁ hg hg₁ hσ j f hf ℓ hGap
  have hEnvelope := integral_physicalCoupledPoissonEnvelope_le_local_energy φ W W hε rate hB strength
    counterterm m hm q hq hδ z G hK hb hWidth a L hL hσ j f hpr hpc hN hT₀ hRare hTail hClip
  let X := ∫ p, Complex.exp ((W.evaluate ℓ p.1 : ℂ)*Complex.I)*
    physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f z (φ.sample W ε p.1,p.2) ∂P.prod M₁
  let ℓ₀ := whiteNoiseRegionalTest (A∪T)ᶜ (measurableSet_closedBall.union measurableSet_closedBall).compl ℓ
  let Y := ∫ p, Complex.exp ((W.evaluate ℓ₀ p.1 : ℂ)*Complex.I)*
    physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f z (φ.sample W ε p.1,p.2) ∂P.prod M₁
  change ‖X‖ ≤ _
  calc
    ‖X‖ = ‖(X-Y)+Y‖ := by rw [sub_add_cancel]
    _ ≤ ‖X-Y‖+‖Y‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hOmit (hContour.trans hEnvelope)).trans_eq (add_comm _ _)

end
end FixedMass
