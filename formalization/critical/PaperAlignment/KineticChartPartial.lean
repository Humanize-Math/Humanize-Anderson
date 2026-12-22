import PaperAlignment.KineticChartJet

noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
set_option maxHeartbeats 960000
set_option maxRecDepth 3100

theorem chart_partial (L : ℝ) [Fact (0 < L)] (u : RareWeakPDETest) (j : Fin 4)
    (hu : tsupport u.value ⊆ rareCenteredOpenCell L)
    (hv : tsupport (partialTest u j).value ⊆ rareCenteredOpenCell L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (rareCenteredComplexRestriction L (partialTest u j).asLp) k =
      Complex.I * (periodicFrequency L k j : ℂ) *
        (torusOperatorFourierBasis L).repr (rareCenteredComplexRestriction L u.asLp) k := by
  let f (z : X) := (u.value z : ℂ)
  let g (z : X) := ((partialTest u j).value z : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp u.smooth
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (partialTest u j).smooth
  have h₀ (v : RareWeakPDETest) : tsupport (fun z => (v.value z : ℂ)) ⊆ tsupport v.value :=
    closure_mono fun x hx hK => hx (by simp only [hK,Complex.ofReal_zero])
  have h₁ (v : RareWeakPDETest) :
      (fun z => (v.asLp z : ℂ)) =ᵐ[(volume : Measure X)] fun z => (v.value z : ℂ) :=
    (MemLp.coeFn_toLp _ : ⇑v.asLp =ᵐ[volume] v.value).mono fun _ hz => congrArg Complex.ofReal hz
  have hFc : HasCompactSupport f := u.compact.of_isClosed_subset isClosed_closure (h₀ u)
  have hGc : HasCompactSupport g := (partialTest u j).compact.of_isClosed_subset isClosed_closure (h₀ _)
  have hSupp : tsupport f ⊆ rareCenteredOpenCell L := (h₀ u).trans hu
  have hG : tsupport g ⊆ rareCenteredOpenCell L := (h₀ _).trans hv
  rw [chart_periodic L _ (h₁ _) hf hFc hSupp,chart_periodic L _ (h₁ _) hg hGc hG]
  let F := rareCenteredSmoothPeriodization L hf hFc hSupp
  let G := rareCenteredSmoothPeriodization L hg hGc hG
  let v := torusInitialDataL2 F
  let w := torusInitialDataL2 G
  let e := (torusOperatorFourierBasis L).repr
  have hF : ContDiff ℝ ∞ (fun z => F (torusProjection4 L z)) :=
    rareCenteredSmoothPeriodization_contDiff L hf hFc hSupp
  have hImage : ∀ z, G (torusProjection4 L z) =
      smoothDirectionalJet (Pi.single j (1:ℝ)) (fun x => F (torusProjection4 L x)) 1 z := by
    intro z
    refine Eq.trans ?_ (jet_chart L hf hFc hSupp _ z).symm
    rw [show smoothDirectionalJet (Pi.single j (1:ℝ)) f 1 = g from complex_first u j]
    rfl
  have hGco : ⇑w =ᵐ[(volume : Measure (PAMTorus L))] G := ContinuousMap.coeFn_toLp _ G
  have hFco : ⇑v =ᵐ[(volume : Measure (PAMTorus L))] F := ContinuousMap.coeFn_toLp _ F
  have hp := torusProjection4_measurePreserving L
  have hFc' : (∫ x, conj (torusOperatorModeFn L k x) * F x) = e v k := by
    rw [torusSmoothBasis_repr]
    exact integral_congr_ae (hFco.symm.mono (fun _ hx => congrArg (_ * ·) hx))
  have hMeasure : (∫ z, conj (torusOperatorModeFn L k z) * G z) =
      ∫ x, conj (torusOperatorModeFn L k (torusProjection4 L x)) * G (torusProjection4 L x) ∂periodMeasure4 L := by
    have hM : AEStronglyMeasurable (fun z : PAMTorus L => conj (torusOperatorModeFn L k z) * G z) volume :=
      ((Complex.continuous_conj.comp (torusSmoothMode_continuous k)).mul G.continuous).aestronglyMeasurable
    rw [← hp.map_eq] at hM ⊢
    exact integral_map hp.measurable.aemeasurable hM
  change (torusOperatorFourierBasis L).repr w k = _
  rw [torusSmoothBasis_repr, integral_congr_ae (hGco.mono (fun _ hx => congrArg (_ * ·) hx)),
    hMeasure]

  simp_rw [hImage]
  simpa only [pow_one] using (torusSmoothDirectionalJet_spatialCoefficient F hF k j 1).trans
    (congrArg ((Complex.I * (periodicFrequency L k j : ℂ)) ^ 1 * ·) hFc')

end Critical.Modes.Anisotropic
