import FixedMass.RareCenteredSmoothTest
import FixedMass.RareRescaling
import PAM4D.TorusInitialDataSmooth

/-! Identification of the differential term in a compactly supported
test on the centered torus chart. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem rareDirectionalJet_eq_iterated
    (f : Coordinates 4 → ℂ) (hf : ContDiff ℝ ∞ f) (d : Coordinates 4) (n : ℕ) :
    smoothDirectionalJet d f n = fun x => iteratedFDeriv ℝ n f x (fun _ => d) := by
  induction n with
  | zero =>
    funext x
    exact (iteratedFDeriv_zero_apply (fun _ : Fin 0 => d)).symm
  | succ n ih =>
    funext x
    rw [smoothDirectionalJet,ih,iteratedFDeriv_succ_apply_left]
    let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Coordinates 4) ℂ (fun _ => d)
    change fderiv ℝ (A ∘ iteratedFDeriv ℝ n f) x d =
      A (fderiv ℝ (iteratedFDeriv ℝ n f) x d)
    have h := (A.hasFDerivAt (x := iteratedFDeriv ℝ n f x)).comp x
      ((hf.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (by simp)) x).hasFDerivAt)
    exact congrArg (· d) h.fderiv

def rareNegativeLaplacianComplex (f : Coordinates 4 → ℂ) (x : Coordinates 4) : ℂ :=
  -(∑ j : Fin 4, smoothDirectionalJet (Pi.single j (1 : ℝ)) f 2 x)

theorem contDiff_rareNegativeLaplacianComplex {f : Coordinates 4 → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rareNegativeLaplacianComplex f) :=
  (ContDiff.sum fun j _ => smoothDirectionalJet_contDiff (Pi.single j (1 : ℝ)) hf 2).neg

theorem tsupport_rareNegativeLaplacianComplex_subset {f : Coordinates 4 → ℂ} (hf : ContDiff ℝ ∞ f) :
    tsupport (rareNegativeLaplacianComplex f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  apply hx
  have hD : iteratedFDeriv ℝ 2 f x = 0 := by
    by_contra h'
    exact h (support_iteratedFDeriv_subset (𝕜 := ℝ) 2 h')
  simp only [rareNegativeLaplacianComplex,rareDirectionalJet_eq_iterated f hf, hD,
    ContinuousMultilinearMap.zero_apply,Finset.sum_const_zero,neg_zero]

private theorem rareIteratedFDeriv_of_eventuallyEq
    {f g : Coordinates 4 → ℂ} {x : Coordinates 4} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have h' : f =ᶠ[𝓝[Set.univ] x] g := by simpa only [nhdsWithin_univ] using h
  simpa only [iteratedFDerivWithin_univ] using h'.iteratedFDerivWithin_eq (𝕜 := ℝ) h.self_of_nhds n

theorem rareNegativeLaplacianComplex_centeredLift (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → ℂ} (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) (x : Coordinates 4) :
    rareNegativeLaplacianComplex (fun z => f (rareCenteredRepresentative L (torusProjection4 L z))) x =
      rareNegativeLaplacianComplex f (rareCenteredRepresentative L (torusProjection4 L x)) := by
  let g (z : Coordinates 4) := f (rareCenteredRepresentative L (torusProjection4 L z))
  have hg : ContDiff ℝ ∞ g := contDiff_rareCenteredLift L hf hFc hSupp
  change rareNegativeLaplacianComplex g x = _
  simp only [rareNegativeLaplacianComplex,rareDirectionalJet_eq_iterated g hg,rareDirectionalJet_eq_iterated f hf]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : torusProjection4 L x ∈ torusProjection4 L '' tsupport f
  · obtain ⟨y,hy,hxy⟩ := hx
    obtain ⟨ℓ,hℓ,hEq⟩ := rareCenteredLift_eq_near_support L hSupp hy hxy.symm
    rw [rareIteratedFDeriv_of_eventuallyEq hEq 2,iteratedFDeriv_comp_sub,hℓ,← hxy,
      rareCenteredRepresentative_projection L (rareCenteredOpenCell_subset L (hSupp hy))]
  · have hEq := rareCenteredLift_eq_zero_off_support L hFc hx
    rw [rareIteratedFDeriv_of_eventuallyEq hEq 2,iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]
    have hNot : rareCenteredRepresentative L (torusProjection4 L x) ∉ tsupport f := fun h =>
      hx ⟨_,h,torusProjection4_rareCenteredRepresentative L _⟩
    have hD : iteratedFDeriv ℝ 2 f (rareCenteredRepresentative L (torusProjection4 L x)) = 0 := by
      by_contra h
      exact hNot (support_iteratedFDeriv_subset (𝕜 := ℝ) 2 h)
    rw [hD,Pi.zero_apply]

/-- The chart test is in the physical Fourier domain. Its massive free
image is the periodic realization of the Euclidean negative Laplacian
plus the small mass term. -/
theorem rareCenteredSmoothPeriodization_free_domain (L m : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → ℂ} (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) :
    let F := rareCenteredSmoothPeriodization L hf hFc hSupp
    let G := rareCenteredSmoothPeriodization L (contDiff_rareNegativeLaplacianComplex hf)
      (hFc.of_isClosed_subset isClosed_closure (tsupport_rareNegativeLaplacianComplex_subset hf))
      ((tsupport_rareNegativeLaplacianComplex_subset hf).trans hSupp)
    ∃ k : torusFreeDomain L, (k : PhysicalTorusL2 L) = torusInitialDataL2 F ∧
      rareTorusMassive L m k = torusInitialDataL2 G + (m : ℂ) • torusInitialDataL2 F := by
  intro F G
  let v := torusInitialDataL2 F
  let w := torusInitialDataL2 G
  let e := (torusOperatorFourierBasis L).repr
  have hF : ContDiff ℝ ∞ (fun z => F (torusProjection4 L z)) :=
    rareCenteredSmoothPeriodization_contDiff L hf hFc hSupp
  have hImage : ∀ z, G (torusProjection4 L z) =
      rareNegativeLaplacianComplex (fun x => F (torusProjection4 L x)) z :=
    fun z => (rareNegativeLaplacianComplex_centeredLift L hf hFc hSupp z).symm
  have hGco : ⇑w =ᵐ[(volume : Measure (PAMTorus L))] G := ContinuousMap.coeFn_toLp _ G
  have hFco : ⇑v =ᵐ[(volume : Measure (PAMTorus L))] F := ContinuousMap.coeFn_toLp _ F
  have hCoef (k : Grid 4) : e w k = (squareSum (periodicFrequency L k) : ℂ) * e v k := by
    let M (z : Coordinates 4) := conj (torusOperatorModeFn L k (torusProjection4 L z))
    let A (j : Fin 4) (z : Coordinates 4) := M z *
      smoothDirectionalJet (Pi.single j (1 : ℝ)) (fun x => F (torusProjection4 L x)) 2 z
    have hCM : Continuous M := Complex.continuous_conj.comp
      ((torusSmoothMode_continuous k).comp (complexHeatProjection_quotient L).continuous)
    have hA (j : Fin 4) : Integrable (A j) (periodMeasure4 L) := by
      have hCont : Continuous (A j) := hCM.mul (smoothDirectionalJet_contDiff _ hF 2).continuous
      have hCompact := (torusSmooth_compactCell (Fact.out : 0 < L)).1
      have hI : IntegrableOn (A j) (Icc (0 : Coordinates 4) (fun _ => L)) :=
        hCont.continuousOn.integrableOn_compact hCompact
      exact hI.mono_set (fun z hz => by
        have hL : 0 < L := Fact.out
        rw [periodCell_eq_pi hL] at hz
        exact ⟨fun i => (hz i (mem_univ i)).1,fun i => (hz i (mem_univ i)).2.le⟩)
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
    simp_rw [hImage,rareNegativeLaplacianComplex,mul_neg,Finset.mul_sum]
    rw [integral_neg,integral_finset_sum _ (fun j _ => hA j)]
    have hJet (j : Fin 4) : (∫ z, A j z ∂periodMeasure4 L) =
        (Complex.I * (periodicFrequency L k j : ℂ)) ^ 2 * e v k :=
      (torusSmoothDirectionalJet_spatialCoefficient F hF k j 2).trans
        (congrArg ((Complex.I * (periodicFrequency L k j : ℂ)) ^ 2 * ·) hFc')
    change -(∑ j : Fin 4, ∫ z, A j z ∂periodMeasure4 L) = _
    simp only [hJet]
    rw [← Finset.sum_mul,← neg_mul]
    congr 1
    dsimp only [squareSum]
    rw [Complex.ofReal_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow,Complex.I_sq,neg_mul,one_mul,neg_neg,Complex.ofReal_pow]
  let u := torusFreeResolventDomain (L := L) 1 (by simp) (v + w)
  have hU : (u : PhysicalTorusL2 L) = v := by
    apply e.injective
    ext k
    change e (torusFreeResolvent (L := L) 1 (by simp) (v + w)) k = _
    rw [torusFreeResolvent_repr]
    simp only [map_add,lp.coeFn_add,Pi.add_apply]
    change _ * (e v k + e w k) = e v k
    rw [hCoef]
    change (1 + (squareSum (periodicFrequency L k) : ℂ))⁻¹ *
      (e v k + (squareSum (periodicFrequency L k) : ℂ) * e v k) = e v k
    rw [show e v k + (squareSum (periodicFrequency L k) : ℂ) * e v k =
      (1 + (squareSum (periodicFrequency L k) : ℂ)) * e v k by ring,← mul_assoc,inv_mul_cancel₀]
    · simp
    · have h : 0 < (1 : ℝ) + squareSum (periodicFrequency L k) :=
        add_pos_of_pos_of_nonneg zero_lt_one (squareSum_nonneg _)
      exact_mod_cast h.ne'
  refine ⟨u,hU,?_⟩
  have hM := torusFreeGenerator_resolvent (L := L) 1 (by simp) (v + w)
  have hGen : torusFreeGenerator L u = v + w := by simpa only [u,sub_self,zero_smul,add_zero] using hM
  change torusFreeGenerator L u + ((m : ℂ) - 1) • (u : PhysicalTorusL2 L) = _
  rw [hGen,hU,sub_smul,one_smul]
  abel

/-- The tested left side of the finite equation moves the differential
operator onto the actual periodization of the Euclidean test. -/
theorem rareCenteredSmoothPeriodization_free_testing (L m : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → ℂ} (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) (u : torusFreeDomain L) :
    let F := rareCenteredSmoothPeriodization L hf hFc hSupp
    let G := rareCenteredSmoothPeriodization L (contDiff_rareNegativeLaplacianComplex hf)
      (hFc.of_isClosed_subset isClosed_closure (tsupport_rareNegativeLaplacianComplex_subset hf))
      ((tsupport_rareNegativeLaplacianComplex_subset hf).trans hSupp)
    ⟪torusInitialDataL2 F,rareTorusMassive L m u⟫_ℂ =
      ⟪torusInitialDataL2 G,(u : PhysicalTorusL2 L)⟫_ℂ +
        (m : ℂ) * ⟪torusInitialDataL2 F,(u : PhysicalTorusL2 L)⟫_ℂ := by
  intro F G
  obtain ⟨k,hk,hGen⟩ := rareCenteredSmoothPeriodization_free_domain L m hf hFc hSupp
  have hSym : ⟪(k : PhysicalTorusL2 L),rareTorusMassive L m u⟫_ℂ =
      ⟪rareTorusMassive L m k,(u : PhysicalTorusL2 L)⟫_ℂ := by
    simp only [rareTorusMassive,LinearMap.add_apply,LinearMap.smul_apply,Submodule.subtype_apply,
      inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      torusFreeGenerator_symmetric k u,map_sub,Complex.conj_ofReal,map_one]
  calc
    _ = ⟪rareTorusMassive L m k,(u : PhysicalTorusL2 L)⟫_ℂ := by rw [← hk,hSym]
    _ = _ := by rw [hGen,inner_add_left,inner_smul_left,Complex.conj_ofReal]

end FixedMass
