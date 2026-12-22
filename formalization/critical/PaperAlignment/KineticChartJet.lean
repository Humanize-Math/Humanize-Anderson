import PaperAlignment.TalentiHessian
import FixedMass.RareCenteredTestedLaplacian

/-! Compact tests and exact derivatives on the centered torus chart. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
set_option maxHeartbeats 960000
set_option maxRecDepth 3100

theorem chart_periodic (L : ℝ) [Fact (0 < L)]
    (f : EuclideanRealL2) {g : Coordinates 4 → ℂ}
    (hFg : (fun x => (f x : ℂ)) =ᵐ[(volume : Measure (Coordinates 4))] g)
    (hg : ContDiff ℝ ∞ g) (hGc : HasCompactSupport g)
    (hSupp : tsupport g ⊆ rareCenteredOpenCell L) :
    rareCenteredComplexRestriction L f = torusInitialDataL2 (rareCenteredSmoothPeriodization L hg hGc hSupp) := by
  let F := rareCenteredSmoothPeriodization L hg hGc hSupp
  let r := rareCenteredTorusRestriction L f
  let μ : Measure (PAMTorus L) := volume
  let ρ := rareCenteredRepresentative L
  have hPull : ∀ᵐ x ∂μ, (f (ρ x) : ℂ) = g (ρ x) :=
    (rareCenteredRepresentative_measurePreserving L).quasiMeasurePreserving.ae (ae_restrict_of_ae hFg)
  have hC : ⇑(rareTorusComplexify L r) =ᵐ[μ] fun x => (r x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL r
  have hR : ⇑r =ᵐ[μ] f ∘ ρ := rareCenteredTorusRestriction_coe L f
  have hF : ⇑(torusInitialDataL2 F) =ᵐ[μ] F :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ F
  apply Lp.ext
  filter_upwards [hC,hR,hF,hPull] with x hxC hxR hxF hxPull
  change rareTorusComplexify L r x = torusInitialDataL2 F x
  rw [hxC,hxR,hxF]
  exact hxPull

private theorem local_jet_eq
    {f g : Coordinates 4 → ℂ} {x : Coordinates 4} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have h' : f =ᶠ[𝓝[Set.univ] x] g := by simpa only [nhdsWithin_univ] using h
  simpa only [iteratedFDerivWithin_univ] using h'.iteratedFDerivWithin_eq (𝕜 := ℝ) h.self_of_nhds n

theorem jet_chart (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → ℂ} (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) (d x : Coordinates 4) :
    smoothDirectionalJet d (fun z => f (rareCenteredRepresentative L (torusProjection4 L z))) 1 x =
      smoothDirectionalJet d f 1 (rareCenteredRepresentative L (torusProjection4 L x)) := by
  let g (z : Coordinates 4) := f (rareCenteredRepresentative L (torusProjection4 L z))
  have hg : ContDiff ℝ ∞ g := contDiff_rareCenteredLift L hf hFc hSupp
  change smoothDirectionalJet d g 1 x = _
  simp only [rareDirectionalJet_eq_iterated g hg,rareDirectionalJet_eq_iterated f hf]
  by_cases hx : torusProjection4 L x ∈ torusProjection4 L '' tsupport f
  · obtain ⟨y,hy,hxy⟩ := hx
    obtain ⟨ℓ,hℓ,hEq⟩ := rareCenteredLift_eq_near_support L hSupp hy hxy.symm
    rw [local_jet_eq hEq 1,iteratedFDeriv_comp_sub,hℓ,← hxy,
      rareCenteredRepresentative_projection L (rareCenteredOpenCell_subset L (hSupp hy))]
  · have hEq := rareCenteredLift_eq_zero_off_support L hFc hx
    rw [local_jet_eq hEq 1,iteratedFDeriv_const_of_ne (by decide : (1 : ℕ) ≠ 0)]
    have hNot : rareCenteredRepresentative L (torusProjection4 L x) ∉ tsupport f := fun h =>
      hx ⟨_,h,torusProjection4_rareCenteredRepresentative L _⟩
    have hD : iteratedFDeriv ℝ 1 f (rareCenteredRepresentative L (torusProjection4 L x)) = 0 := by
      by_contra h
      exact hNot (support_iteratedFDeriv_subset (𝕜 := ℝ) 1 h)
    rw [hD,Pi.zero_apply]


def partialTest (k : RareWeakPDETest) (i : Fin 4) : RareWeakPDETest :=
  ⟨rareDirectionalDerivative (Pi.single i 1) k.value,
    rareDirectionalDerivative_contDiff k.smooth _,k.compact.fderiv_apply ℝ _⟩

theorem complex_first (k : RareWeakPDETest) (i : Fin 4) :
    smoothDirectionalJet (Pi.single i (1:ℝ)) (fun x => (k.value x : ℂ)) 1 =
      fun x => ((partialTest k i).value x : ℂ) := by
  ext x
  have he := (Complex.ofRealCLM.hasFDerivAt.comp x
    ((k.smooth.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun T : X →L[ℝ] ℂ => T (Pi.single i 1)) he

end Critical.Modes.Anisotropic
