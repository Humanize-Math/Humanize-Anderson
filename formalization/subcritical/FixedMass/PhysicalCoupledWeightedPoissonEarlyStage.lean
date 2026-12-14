import FixedMass.PhysicalCoupledWeightedPoissonStageBound
import FixedMass.PhysicalCoupledWeightedPoissonDecay
import FixedMass.PhysicalCoupledGeometricError

/-! The quantitative early-stage step of the real physical schedule.
The numerical logarithmic power is immaterial to the LD margin. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledWeightedPoissonEarlyStage_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6200000 in
theorem eventually_physicalWeightedSchedulePhase_early_step_le
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B strength m δ c Bw A K cut ball outer count entry N₀ T₀ T F : ℝ}
    (hB : 0 ≤ B) (hStrength : 0 < strength) (hm : 0 < m) (hδ : 0 < δ)
    (hc : 0 < c) (hBw : 0 < Bw) (hA : 12 ≤ A) (hK : 0 ≤ K) (hBall : 0 < ball)
    (hOuter : 0 ≤ outer) (hN₀ : 0 ≤ N₀) (hT₀ : 0 ≤ T₀) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (ℓ : RealTorusL2) {Mℓ : ℝ} (hMℓ : 0 ≤ Mℓ)
    (hℓ : ∀ᵐ x ∂(volume : Measure UnitTorus), |ℓ x| ≤ Mℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in cutoffFilter,
    ∀ (hε : 0 < ε) (counterterm : ℝ) {n : ℕ} (q : Fin (n+1) → ScreeningRadius)
      (j : Finset J) (f : J → UnitTorusL2) {pr : ℝ},
      let b := q (Fin.last n)
      let r := b.radius
      let L := logCutoff ε
      let g := coupling strength ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
      let β (p : Ω) := Complex.exp ((W.evaluate ℓ p : ℂ)*Complex.I)
      (∀ i, c*ε ≤ (q i).radius ∧ (q i).radius ≤ r ∧ (q i).delta = δ) →
      r ≤ 1 → b.width = Bw*r → b.width ≤ 8 → ((n+1 : ℕ) : ℝ) ≤ T*L →
      (∀ z, Nonempty (PhysicalLocalInsertionGeometry q φ ε z K cut ball outer count entry)) →
      (∀ i ∈ j, unitTorusL2Conjugation (f i) = f i) → (∑ i ∈ j, ‖f i‖^2) ≤ F →
      (∀ (z : UnitTorus) (k₀ k₁ : Fin (n+1) → ℕ)
        (loc₀ : ∀ i, Fin (k₀ i) → UnitTorus) (loc₁ : ∀ i, Fin (k₁ i) → UnitTorus)
        (proj : PhysicalCoupledLocationStage → ScreeningLocationStage)
        (hProj : ∀ s, (proj s).radius = s.radius) (η : C(UnitTorus, ℂ)),
        let R := entry*r+ε*φ.radius
        let ss := (physicalCountedCoupledPrefix k₀ k₁ q loc₀ loc₁ z (closedBall z (entry*r)) R).map proj
        let T := closedBall z (ball*r)
        let d := φ.coordinateProfile hε (localCubeGaussianDirection r T measurableSet_closedBall)
        let U := localizedGaussianScreeningInitial hB strength ε counterterm η d
        ∀ t (u : ScreeningLocationMarks ss), screeningLocationAllMarksInUnitInterval ss u →
          physicalScreeningGapAt m hm b.radius_pos b.delta
            ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t)) →
      0 ≤ pr → (physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).real
        {p | screeningEnergy m hm b V p 0 < 5*b.delta} ≤ pr →
      (∀ z, (physicalScreeningProductLaw P L q).real {p |
        N₀*L^7 < physicalScheduleRareCandidateCount m hm U q r (closedBall z (count*r)) p} ≤
          T₀*Real.exp (-(L^2/2))) →
      P.real {ω | clampedPotential B strength ε (φ.sample W ε ω) ≠ rawPotential strength ε (φ.sample W ε ω)} ≤
        Real.exp (-A*L) →
      ‖physicalWeightedSchedulePhase P m hm U q (g^2) g j f L β -
        physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castSucc) (g^2) g j f L β‖ ≤
        C*L^15*r⁻¹^2*pr+3*Real.exp (-L) := by
  let vMin := (2*(2*ball)^4)⁻¹
  let vMax := ((2*ball)^4)⁻¹
  let H₀ := vMin⁻¹+(8+32*Real.exp 2)/δ+(8*A^2/δ)*(2*N₀)
  let C := (2*(1+10*H₀)*localTransferConstant 2 K/strength^2)*(Real.sqrt outer)^4*
        ((strength^2)⁻¹^2+1)*F
  have hVmin : 0 < vMin := by unfold vMin; positivity
  have hVmax : 0 < vMax := by unfold vMax; positivity
  have hH₀ : 0 ≤ H₀ := by unfold H₀; positivity
  have hC : 0 ≤ C := by unfold C localTransferConstant; positivity
  let V₀ := 1+Mℓ^2*(2*max entry ball)^4
  have hV₀ : 0 < V₀ := by unfold V₀; positivity
  refine ⟨C+2,add_nonneg hC (by norm_num),?_⟩
  have hNoise := eventually_physicalPoisson_localNoise_tail_le hc hV₀
  have hErr := eventually_geometric_physicalPoisson_nonreference hStrength hc hδ hA hVmin hVmax hN₀ hT₀ hT hK hF
  have hHole := tendsto_logCutoff_atTop.eventually (eventually_physicalPoisson_uncovered_error_le hBw hc)
  have hLmin := tendsto_logCutoff_atTop.eventually_ge_atTop (max 1 (strength^2))
  filter_upwards [hErr,hHole,hLmin,hNoise] with ε hErr' hHole' hL' hNoise'
  intro hε counterterm n q j f pr b r L g U V β hScale hr₁ hWidth hSmall hLen hGeom hf hFn hGap hpr hRare hTail hClip
  have hL : 1 ≤ L := (le_max_left _ _).trans hL'
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := b.radius_pos
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr hL₀)
  have hg₁ : g ≤ 1 := by
    change strength/Real.sqrt L ≤ 1
    apply (div_le_one (Real.sqrt_pos.mpr hL₀)).mpr
    exact (Real.le_sqrt hStrength.le hL₀.le).mpr ((le_max_right _ _).trans hL')
  have hFine (i : Fin (n+1)) : c*ε ≤ (q i).radius := (hScale i).1
  let H := L/vMin+(8+32*Real.exp 2)/δ+(8*(A*L)^2/δ)*(2*(N₀*L^7))
  let err := Real.exp (-L)/(L^2*r⁻¹^4)
  have hRate : 0 < L^2*r⁻¹^4 := by positivity
  have hpc : 0 ≤ 2*Real.exp (-A*L) := by positivity
  have hBound := norm_physicalWeightedSchedulePhase_lastStep_le_coupled_contour φ W hε hB strength counterterm m hm q
    (fun i ↦ (hScale i).2.1) hδ (fun i ↦ (hScale i).2.2) hGeom hK hBall hOuter Bw A L hBw
    (by linarith : 0 < A) hL₀ (one_le_mul_of_one_le_of_one_le (by linarith) hL)
    hWidth hSmall hr₁ hg hg₁ (sq_pos_of_pos hg) j f hf ℓ hMℓ hℓ hpr hpc
    (show 0 ≤ N₀*L^7 by positivity) (show 0 ≤ T₀*Real.exp (-(L^2/2)) by positivity) (err := err)
    hGap hRare hTail
  have hClip' (z : UnitTorus) (v : ℝ≥0) :
      let rate := physicalPrefixDilutedRate q L v
      let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
      let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
      let A₀ := closedBall z (entry*r)
      let ξ (p : (Ω × Ω) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
        φ.sample W ε p.1.1
      let ζ (p : (Ω × Ω) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
        φ.sample (regionalResampledWhiteNoise W W A₀ᶜ measurableSet_closedBall.compl) ε p.1
      ((P.prod P).prod (M₀.prod M₁)).real {p | clampedPotential B strength ε (ξ p) ≠ rawPotential strength ε (ξ p) ∨
        clampedPotential B strength ε (ζ p) ≠ rawPotential strength ε (ζ p)} ≤ 2*Real.exp (-A*L) := by
    intro rate M₀ M₁ A₀ ξ ζ
    let M₀' (i : Fin (n+1)) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁' (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
    letI : ∀ i, IsProbabilityMeasure (M₀' i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
    letI : ∀ i, IsProbabilityMeasure (M₁' i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
    letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure M₀'
    letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure M₁'
    exact measureReal_coupled_raw_clipping_le_of_sample_clipping (M₀.prod M₁) φ W W hε hB strength A₀
      measurableSet_closedBall hClip
  have hH : 0 ≤ H := by unfold H; positivity
  have hLocal : 0 ≤ localTransferConstant 2 K := by unfold localTransferConstant; positivity
  have hPref := physicalPoisson_main_prefactor_le hStrength hL hH hH₀
    (countScore_polynomial_bound hL hVmin hδ hN₀) hK hF (a := outer) hr.le hr₁
  have hHoleRate : 2*((11*(1/(b.width/16)))^4*Real.exp (-((Bw/8)^4*L^2))) ≤ Real.exp (-L) := by
    rw [hWidth]
    exact hHole' ((exp_neg_logCutoff hε).symm ▸ hFine (Fin.last n))
  have hFinal := hBound hClip' (fun v hv₀ hv₁ ↦ (le_div_iff₀ hRate).mpr
    (by
      have h := hErr' q v hε hr₁ hFine hv₁.le hLen
      rw [mul_comm (L^2*r⁻¹^4)] at h
      refine le_trans ?_ h
      change _ ≤ _
      gcongr <;> simpa only [L, neg_mul] using le_rfl (a := -(A*logCutoff ε))))
  have hAmp : (2*(1+10*L*H)*localTransferConstant 2 K/(g^2))*L^2*r⁻¹^2*pr*(Real.sqrt outer)^4*
      (((g^2)⁻¹)^2+r^4)*(∑ i ∈ j, ‖f i‖^2) ≤ C*L^15*r⁻¹^2*pr := by
    let F' := ∑ i ∈ j, ‖f i‖^2
    have hF' : 0 ≤ F' := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc
      _ = ((2*(1+10*L*H)*localTransferConstant 2 K/(g^2))*L^2*(Real.sqrt outer)^4*
          (((g^2)⁻¹)^2+r^4)*F')*(r⁻¹^2*pr) := by unfold F'; ring
      _ ≤ ((2*(1+10*L*H)*localTransferConstant 2 K/(g^2))*L^2*(Real.sqrt outer)^4*
          (((g^2)⁻¹)^2+r^4)*F)*(r⁻¹^2*pr) := by gcongr
      _ ≤ (C*L^15)*(r⁻¹^2*pr) :=
        mul_le_mul_of_nonneg_right hPref (by positivity)
      _ = _ := by ring
  have hErrEq : L^2*r⁻¹^4*err = Real.exp (-L) := by
    unfold err
    exact mul_div_cancel₀ _ hRate.ne'
  have hOmitMain := physicalPoisson_localNoise_main_le hL hr hpr
  have hOmitTail := hNoise' hε (hFine (Fin.last n))
  have hNoiseEq : L^2*r⁻¹^4*(err+(2*(L*r^2)*pr+8*Real.exp (-(L^2/(2*V₀))))) =
      Real.exp (-L)+L^2*r⁻¹^4*(2*(L*r^2)*pr)+L^2*r⁻¹^4*(8*Real.exp (-(L^2/(2*V₀)))) := by
    rw [← hErrEq]
    ring
  have hFinal' : ‖physicalWeightedSchedulePhase P m hm U q (g^2) g j f L β -
      physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castSucc) (g^2) g j f L β‖ ≤
      2*((11*(1/(b.width/16)))^4*Real.exp (-((Bw/8)^4*L^2)))+
      ((2*(1+10*L*H)*localTransferConstant 2 K/(g^2))*L^2*r⁻¹^2*pr*(Real.sqrt outer)^4*
        (((g^2)⁻¹)^2+r^4)*(∑ i ∈ j, ‖f i‖^2)+
        L^2*r⁻¹^4*(err+(2*(L*r^2)*pr+8*Real.exp (-(L^2/(2*V₀)))))) := hFinal
  exact hFinal'.trans (by rw [hNoiseEq]; linarith only [hAmp,hHoleRate,hOmitMain,hOmitTail])

end
end FixedMass
